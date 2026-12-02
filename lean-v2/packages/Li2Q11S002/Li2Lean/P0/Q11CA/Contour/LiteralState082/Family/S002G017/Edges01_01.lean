/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G017.Coordinates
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
def q11EdgeS002G017082P01U : Rat := ((316945616972157767807 : Rat) / 157127062124604402500)
def q11EdgeS002G017082P01LogArgument : Rat := ((101173180600305171320866456231488925589249 : Rat) / 24688913651909291369707167122382006250000)
def q11EdgeS002G017082P01AtanArgument : Rat := ((316945616972157767807 : Rat) / 26807769068750000000)
theorem q11EdgeS002G017082P01U_exact : q11EdgeS002G017082X - pinnedEdge 1 = q11EdgeS002G017082P01U := by
  have hBridge1 : q11EdgeS002G017082X = N3.frac (751736530537768837489) (314254124249208805000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157127062124604402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751736530537768837489 : Int) * 32 - (12 : Int) * 314254124249208805000) * (157127062124604402500 : Int) = (316945616972157767807 : Int) * 314254124249208805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G017082X - pinnedEdge 1) = N3.frac (316945616972157767807) (157127062124604402500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G017082P01U = N3.frac (316945616972157767807) (157127062124604402500) := rfl
  have hInt9 : (157127062124604402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (157127062124604402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (316945616972157767807 : Int) * 157127062124604402500 = (316945616972157767807 : Int) * 157127062124604402500 := rfl
  have hBridge12 : (q11EdgeS002G017082X - pinnedEdge 1) = q11EdgeS002G017082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G017082P01LogArgument_exact : q11EdgeS002G017082P01U ^ 2 + q11EdgeS002G017082Y ^ 2 = q11EdgeS002G017082P01LogArgument := by
  have hBridge1 : q11EdgeS002G017082P01U = N3.frac (316945616972157767807) (157127062124604402500) := rfl
  have hInt2 : (157127062124604402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (157127062124604402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24688913651909291369707167122382006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316945616972157767807 : Int) * (316945616972157767807 : Int) * (24688913651909291369707167122382006250000 : Int) = (100454524117861742078639893731488925589249 : Int) * 157127062124604402500 * 157127062124604402500 := rfl
  have hBridge6 : (q11EdgeS002G017082P01U * q11EdgeS002G017082P01U) = N3.frac (100454524117861742078639893731488925589249) (24688913651909291369707167122382006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P01U ^ 2) = (q11EdgeS002G017082P01U * q11EdgeS002G017082P01U) := pow_two q11EdgeS002G017082P01U
  have hBridge8 : (q11EdgeS002G017082P01U ^ 2) = N3.frac (100454524117861742078639893731488925589249) (24688913651909291369707167122382006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
  have hInt10 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3950226184305486619153146739581121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10723107627500000 : Int) * (10723107627500000 : Int) * (3950226184305486619153146739581121 : Int) = (114985037190948678756250000000000 : Int) * 62850824849841761 * 62850824849841761 := rfl
  have hBridge14 : (q11EdgeS002G017082Y * q11EdgeS002G017082Y) = N3.frac (114985037190948678756250000000000) (3950226184305486619153146739581121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G017082Y ^ 2) = (q11EdgeS002G017082Y * q11EdgeS002G017082Y) := pow_two q11EdgeS002G017082Y
  have hBridge16 : (q11EdgeS002G017082Y ^ 2) = N3.frac (114985037190948678756250000000000) (3950226184305486619153146739581121) := hBridge15.trans hBridge14
  have hInt17 : (24688913651909291369707167122382006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3950226184305486619153146739581121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24688913651909291369707167122382006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((100454524117861742078639893731488925589249 : Int) * 3950226184305486619153146739581121 + (114985037190948678756250000000000 : Int) * 24688913651909291369707167122382006250000) * (24688913651909291369707167122382006250000 : Int) = (101173180600305171320866456231488925589249 : Int) * 24688913651909291369707167122382006250000 * 3950226184305486619153146739581121 := rfl
  have hBridge21 : ((q11EdgeS002G017082P01U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = N3.frac (101173180600305171320866456231488925589249) (24688913651909291369707167122382006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G017082P01LogArgument = N3.frac (101173180600305171320866456231488925589249) (24688913651909291369707167122382006250000) := rfl
  have hInt23 : (24688913651909291369707167122382006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24688913651909291369707167122382006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101173180600305171320866456231488925589249 : Int) * 24688913651909291369707167122382006250000 = (101173180600305171320866456231488925589249 : Int) * 24688913651909291369707167122382006250000 := rfl
  have hBridge26 : ((q11EdgeS002G017082P01U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = q11EdgeS002G017082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G017082P01AtanArgument_exact : q11EdgeS002G017082P01U / q11EdgeS002G017082Y = q11EdgeS002G017082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G017082P01U = N3.frac (316945616972157767807) (157127062124604402500) := rfl
  have hBridge2 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
  have hInt3 : (157127062124604402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26807769068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10723107627500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (316945616972157767807 : Int) * 62850824849841761 * (26807769068750000000 : Int) = (316945616972157767807 : Int) * 157127062124604402500 * (10723107627500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G017082P01U / q11EdgeS002G017082Y) = N3.frac (316945616972157767807) (26807769068750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G017082P01AtanArgument = N3.frac (316945616972157767807) (26807769068750000000) := rfl
  have hInt10 : (26807769068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26807769068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (316945616972157767807 : Int) * 26807769068750000000 = (316945616972157767807 : Int) * 26807769068750000000 := rfl
  have hBridge13 : (q11EdgeS002G017082P01U / q11EdgeS002G017082Y) = q11EdgeS002G017082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G017082P01LogK : Int := 2
def q11EdgeS002G017082P01LogDown : Rat := ((140803441751 : Rat) / 137438953472)
def q11EdgeS002G017082P01LogUp : Rat := ((1126427534009 : Rat) / 1099511627776)
def q11EdgeS002G017082P01LogY : Rat := ((3364488279 : Rat) / 278242395223)
theorem q11EdgeS002G017082P01LogK_exact : logRed q11EdgeS002G017082P01LogArgument = q11EdgeS002G017082P01LogK := by
  have hBridge1 : q11EdgeS002G017082P01LogArgument = N3.frac (101173180600305171320866456231488925589249) (24688913651909291369707167122382006250000) := rfl
  have hInt2 : (24688913651909291369707167122382006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8769639288091062943459322481150031776751 : Int) * 101173180600305171320866456231488925589249 + (35937275815493568801247711982452757581935 : Int) * 24688913651909291369707167122382006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G017082P01LogArgument.num = (101173180600305171320866456231488925589249 : Int) ∧ q11EdgeS002G017082P01LogArgument.den = (24688913651909291369707167122382006250000 : Nat) := N3.canonical hInt2 (-8769639288091062943459322481150031776751) (35937275815493568801247711982452757581935) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 101173180600305171320866456231488925589249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (101173180600305171320866456231488925589249 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 101173180600305171320866456231488925589249 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24688913651909291369707167122382006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24688913651909291369707167122382006250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24688913651909291369707167122382006250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (24688913651909291369707167122382006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101173180600305171320866456231488925589249 : Int) * 1 * (98755654607637165478828668489528025000000 : Int) = (101173180600305171320866456231488925589249 : Int) * 24688913651909291369707167122382006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G017082P01LogArgument / pow2z (2 : Int)) = N3.frac (101173180600305171320866456231488925589249) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (98755654607637165478828668489528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98755654607637165478828668489528024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (101173180600305171320866456231488925589249 : Int) * 3 ≤ (4 : Int) * 98755654607637165478828668489528025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91503076629633147952715305263645323232253 rfl
  have hBridge42 : (q11EdgeS002G017082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (98755654607637165478828668489528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98755654607637165478828668489528024999999 rfl
  have hInt45 : (2 : Int) * 98755654607637165478828668489528025000000 ≤ (101173180600305171320866456231488925589249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106008232585641183004942031715410726767747 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G017082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G017082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G017082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 101173180600305171320866456231488925589249 : Int) - (Nat.log2 24688913651909291369707167122382006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G017082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G017082P01LogDown_exact : rdn (q11EdgeS002G017082P01LogArgument / pow2z q11EdgeS002G017082P01LogK) = q11EdgeS002G017082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G017082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G017082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P01LogArgument = N3.frac (101173180600305171320866456231488925589249) (24688913651909291369707167122382006250000) := rfl
  have hInt10 : (24688913651909291369707167122382006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101173180600305171320866456231488925589249 : Int) * 1 * (98755654607637165478828668489528025000000 : Int) = (101173180600305171320866456231488925589249 : Int) * 24688913651909291369707167122382006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P01LogArgument / pow2z q11EdgeS002G017082P01LogK) = N3.frac (101173180600305171320866456231488925589249) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98755654607637165478828668489528025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1126427534008 : Int) * 98755654607637165478828668489528025000000 ≤ (101173180600305171320866456231488925589249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90248647428425706807859870195933755380224 rfl
  have hInt18 : (101173180600305171320866456231488925589249 : Int) * 1099511627776 < ((1126427534008 : Int)+1) * 98755654607637165478828668489528025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8507007179211458670968798293594269619775 rfl
  have hBridge19 : (rdn (q11EdgeS002G017082P01LogArgument / pow2z q11EdgeS002G017082P01LogK)) = N3.frac (1126427534008) 1099511627776 := root129_rdn_cert (1126427534008 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082P01LogDown = N3.frac (140803441751) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1126427534008 : Int) * 137438953472 = (140803441751 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G017082P01LogArgument / pow2z q11EdgeS002G017082P01LogK)) = q11EdgeS002G017082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082P01LogUp_exact : rup (q11EdgeS002G017082P01LogArgument / pow2z q11EdgeS002G017082P01LogK) = q11EdgeS002G017082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G017082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G017082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P01LogArgument = N3.frac (101173180600305171320866456231488925589249) (24688913651909291369707167122382006250000) := rfl
  have hInt10 : (24688913651909291369707167122382006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101173180600305171320866456231488925589249 : Int) * 1 * (98755654607637165478828668489528025000000 : Int) = (101173180600305171320866456231488925589249 : Int) * 24688913651909291369707167122382006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P01LogArgument / pow2z q11EdgeS002G017082P01LogK) = N3.frac (101173180600305171320866456231488925589249) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98755654607637165478828668489528025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1126427534009 : Int)-1) * 98755654607637165478828668489528025000000 < (101173180600305171320866456231488925589249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90248647428425706807859870195933755380223 rfl
  have hInt18 : (101173180600305171320866456231488925589249 : Int) * 1099511627776 ≤ (1126427534009 : Int) * 98755654607637165478828668489528025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8507007179211458670968798293594269619776 rfl
  have hBridge19 : (rup (q11EdgeS002G017082P01LogArgument / pow2z q11EdgeS002G017082P01LogK)) = N3.frac (1126427534009) 1099511627776 := root129_rup_cert (1126427534009 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082P01LogUp = N3.frac (1126427534009) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1126427534009 : Int) * 1099511627776 = (1126427534009 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G017082P01LogArgument / pow2z q11EdgeS002G017082P01LogK)) = q11EdgeS002G017082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082P01LogY_exact : logCoordinate q11EdgeS002G017082P01LogDown = q11EdgeS002G017082P01LogY := by
  have hBridge1 : q11EdgeS002G017082P01LogDown = N3.frac (140803441751) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((140803441751 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (3364488279 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G017082P01LogDown - (1 : Rat)) = N3.frac (3364488279) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((140803441751 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (278242395223 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G017082P01LogDown + (1 : Rat)) = N3.frac (278242395223) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3364488279 : Int) * 137438953472 * (278242395223 : Int) = (3364488279 : Int) * 137438953472 * (278242395223 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G017082P01LogDown - (1 : Rat)) / (q11EdgeS002G017082P01LogDown + (1 : Rat))) = N3.frac (3364488279) (278242395223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G017082P01LogDown = ((q11EdgeS002G017082P01LogDown - (1 : Rat)) / (q11EdgeS002G017082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G017082P01LogDown = N3.frac (3364488279) (278242395223) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G017082P01LogY = N3.frac (3364488279) (278242395223) := rfl
  have hInt23 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3364488279 : Int) * 278242395223 = (3364488279 : Int) * 278242395223 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G017082P01LogDown = q11EdgeS002G017082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G017082P01LogH0 : Rat := ((1070816193426758044198183285498639195337292256769471860470924486908536916763893517309408668336208864748265663660353228 : Rat) / 1070764001654694399097831197974844360992671318855647380912923611357406182971180548752088028347836229147064102509014865)
def q11EdgeS002G017082P01LogH1 : Rat := ((13832008847282060106719962883749760747287164891674322331582655681800365102800885537705566933729 : Rat) / 41492386080252727984345461906441065654204049568488497363990509827843585294997177276460345055555)
def q11EdgeS002G017082P01LogH2 : Rat := ((35733528682571400641635762191985654267772334386934818757756147224479328 : Rat) / 178648983339856722382500718080891543144979754560243042195999610910633265)
def q11EdgeS002G017082P01LogH3 : Rat := ((65937927154767237292415146801580078879135642135 : Rat) / 461512999324284837620734111264283422119002174957)
def q11EdgeS002G017082P01LogH4 : Rat := ((851709013526169220853588 : Rat) / 7664464219443781188753171)
def q11EdgeS002G017082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082P01LogP1 : Rat := ((11319781379528381841 : Rat) / 77418830499432133219729)
def q11EdgeS002G017082P01LogP2 : Rat := ((128137450480317475490786264847898549281 : Rat) / 5993675315899803085983559886549135352194833441)
def q11EdgeS002G017082P01LogP3 : Rat := ((1450487925967337867054727728858498290590023858949324006321 : Rat) / 464023333350277200993508358651666345831116245611020888820778210157489)
def q11EdgeS002G017082P01LogP4 : Rat := ((16419206215595813230358578207110780160852285156977590174215702240824385616961 : Rat) / 35924143792426604315450616369213043856453722570119911137654121063068039216447772533731900481)
def q11EdgeS002G017082P01LogP5 : Rat := ((185861824785938156403330029788316837298193995601890423734681065247088057397105168599202774005201 : Rat) / 2781205199103102335319042072661933405175769659365317872501100289240016059665404022732696177526847348433932733789649)
def q11EdgeS002G017082P01LogP6 : Rat := ((2103915223377029417052018318781841706270404752526804325161535124061072302900131803670507172484281681813354047955041 : Rat) / 215317653893502477680531437425657860670232215412383298346495180874552125629358206004626226963991316598570038934245967529795179054182785121)
theorem q11EdgeS002G017082P01LogH6_exact : hsum (q11EdgeS002G017082P01LogY ^ 2) 6 0 = q11EdgeS002G017082P01LogH6 := by
  have hBridge1 : q11EdgeS002G017082P01LogY = N3.frac (3364488279) (278242395223) := rfl
  have hInt2 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3364488279 : Int) * (3364488279 : Int) * (77418830499432133219729 : Int) = (11319781379528381841 : Int) * 278242395223 * 278242395223 := rfl
  have hBridge6 : (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) = N3.frac (11319781379528381841) (77418830499432133219729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P01LogY ^ 2) = (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) := pow_two q11EdgeS002G017082P01LogY
  have hBridge8 : (q11EdgeS002G017082P01LogY ^ 2) = N3.frac (11319781379528381841) (77418830499432133219729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G017082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G017082P01LogH5_exact : hsum (q11EdgeS002G017082P01LogY ^ 2) 5 1 = q11EdgeS002G017082P01LogH5 := by
  have hBridge1 : q11EdgeS002G017082P01LogY = N3.frac (3364488279) (278242395223) := rfl
  have hInt2 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3364488279 : Int) * (3364488279 : Int) * (77418830499432133219729 : Int) = (11319781379528381841 : Int) * 278242395223 * 278242395223 := rfl
  have hBridge6 : (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) = N3.frac (11319781379528381841) (77418830499432133219729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P01LogY ^ 2) = (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) := pow_two q11EdgeS002G017082P01LogY
  have hBridge8 : (q11EdgeS002G017082P01LogY ^ 2) = N3.frac (11319781379528381841) (77418830499432133219729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11319781379528381841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 77418830499432133219729 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G017082P01LogY ^ 2) * q11EdgeS002G017082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082P01LogY ^ 2) * q11EdgeS002G017082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082P01LogY ^ 2) * q11EdgeS002G017082P01LogH6)) = q11EdgeS002G017082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P01LogY ^ 2) 5 0 q11EdgeS002G017082P01LogH6 q11EdgeS002G017082P01LogH5 q11EdgeS002G017082P01LogH6_exact hBridge32
theorem q11EdgeS002G017082P01LogH4_exact : hsum (q11EdgeS002G017082P01LogY ^ 2) 4 2 = q11EdgeS002G017082P01LogH4 := by
  have hBridge1 : q11EdgeS002G017082P01LogY = N3.frac (3364488279) (278242395223) := rfl
  have hInt2 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3364488279 : Int) * (3364488279 : Int) * (77418830499432133219729 : Int) = (11319781379528381841 : Int) * 278242395223 * 278242395223 := rfl
  have hBridge6 : (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) = N3.frac (11319781379528381841) (77418830499432133219729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P01LogY ^ 2) = (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) := pow_two q11EdgeS002G017082P01LogY
  have hBridge8 : (q11EdgeS002G017082P01LogY ^ 2) = N3.frac (11319781379528381841) (77418830499432133219729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P01LogH4 = N3.frac (851709013526169220853588) (7664464219443781188753171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (851607135493753465417019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11319781379528381841 : Int) * (1 : Int) * (851607135493753465417019 : Int) = (11319781379528381841 : Int) * 77418830499432133219729 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G017082P01LogY ^ 2) * q11EdgeS002G017082P01LogH5) = N3.frac (11319781379528381841) (851607135493753465417019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (851607135493753465417019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7664464219443781188753171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 851607135493753465417019 + (11319781379528381841 : Int) * 9) * (7664464219443781188753171 : Int) = (851709013526169220853588 : Int) * 9 * 851607135493753465417019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082P01LogY ^ 2) * q11EdgeS002G017082P01LogH5)) = N3.frac (851709013526169220853588) (7664464219443781188753171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7664464219443781188753171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7664464219443781188753171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (851709013526169220853588 : Int) * 7664464219443781188753171 = (851709013526169220853588 : Int) * 7664464219443781188753171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082P01LogY ^ 2) * q11EdgeS002G017082P01LogH5)) = q11EdgeS002G017082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P01LogY ^ 2) 4 1 q11EdgeS002G017082P01LogH5 q11EdgeS002G017082P01LogH4 q11EdgeS002G017082P01LogH5_exact hBridge32
theorem q11EdgeS002G017082P01LogH3_exact : hsum (q11EdgeS002G017082P01LogY ^ 2) 3 3 = q11EdgeS002G017082P01LogH3 := by
  have hBridge1 : q11EdgeS002G017082P01LogY = N3.frac (3364488279) (278242395223) := rfl
  have hInt2 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3364488279 : Int) * (3364488279 : Int) * (77418830499432133219729 : Int) = (11319781379528381841 : Int) * 278242395223 * 278242395223 := rfl
  have hBridge6 : (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) = N3.frac (11319781379528381841) (77418830499432133219729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P01LogY ^ 2) = (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) := pow_two q11EdgeS002G017082P01LogY
  have hBridge8 : (q11EdgeS002G017082P01LogY ^ 2) = N3.frac (11319781379528381841) (77418830499432133219729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P01LogH3 = N3.frac (65937927154767237292415146801580078879135642135) (461512999324284837620734111264283422119002174957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P01LogH4 = N3.frac (851709013526169220853588) (7664464219443781188753171) := rfl
  have hInt19 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7664464219443781188753171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65930428474897833945819158752040488874143167851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11319781379528381841 : Int) * (851709013526169220853588 : Int) * (65930428474897833945819158752040488874143167851 : Int) = (1071239981343335227998292791370000713210612 : Int) * 77418830499432133219729 * 7664464219443781188753171 := rfl
  have hBridge23 : ((q11EdgeS002G017082P01LogY ^ 2) * q11EdgeS002G017082P01LogH4) = N3.frac (1071239981343335227998292791370000713210612) (65930428474897833945819158752040488874143167851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65930428474897833945819158752040488874143167851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (461512999324284837620734111264283422119002174957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65930428474897833945819158752040488874143167851 + (1071239981343335227998292791370000713210612 : Int) * 7) * (461512999324284837620734111264283422119002174957 : Int) = (65937927154767237292415146801580078879135642135 : Int) * 7 * 65930428474897833945819158752040488874143167851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082P01LogY ^ 2) * q11EdgeS002G017082P01LogH4)) = N3.frac (65937927154767237292415146801580078879135642135) (461512999324284837620734111264283422119002174957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (461512999324284837620734111264283422119002174957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (461512999324284837620734111264283422119002174957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65937927154767237292415146801580078879135642135 : Int) * 461512999324284837620734111264283422119002174957 = (65937927154767237292415146801580078879135642135 : Int) * 461512999324284837620734111264283422119002174957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082P01LogY ^ 2) * q11EdgeS002G017082P01LogH4)) = q11EdgeS002G017082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P01LogY ^ 2) 3 2 q11EdgeS002G017082P01LogH4 q11EdgeS002G017082P01LogH3 q11EdgeS002G017082P01LogH4_exact hBridge32
theorem q11EdgeS002G017082P01LogH2_exact : hsum (q11EdgeS002G017082P01LogY ^ 2) 2 4 = q11EdgeS002G017082P01LogH2 := by
  have hBridge1 : q11EdgeS002G017082P01LogY = N3.frac (3364488279) (278242395223) := rfl
  have hInt2 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3364488279 : Int) * (3364488279 : Int) * (77418830499432133219729 : Int) = (11319781379528381841 : Int) * 278242395223 * 278242395223 := rfl
  have hBridge6 : (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) = N3.frac (11319781379528381841) (77418830499432133219729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P01LogY ^ 2) = (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) := pow_two q11EdgeS002G017082P01LogY
  have hBridge8 : (q11EdgeS002G017082P01LogY ^ 2) = N3.frac (11319781379528381841) (77418830499432133219729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P01LogH2 = N3.frac (35733528682571400641635762191985654267772334386934818757756147224479328) (178648983339856722382500718080891543144979754560243042195999610910633265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P01LogH3 = N3.frac (65937927154767237292415146801580078879135642135) (461512999324284837620734111264283422119002174957) := rfl
  have hInt19 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (461512999324284837620734111264283422119002174957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35729796667971344476500143616178308628995950912048608439199922182126653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11319781379528381841 : Int) * (65937927154767237292415146801580078879135642135 : Int) * (35729796667971344476500143616178308628995950912048608439199922182126653 : Int) = (746402920011233027123715161469127755276694977242063711245008470535 : Int) * 77418830499432133219729 * 461512999324284837620734111264283422119002174957 := rfl
  have hBridge23 : ((q11EdgeS002G017082P01LogY ^ 2) * q11EdgeS002G017082P01LogH3) = N3.frac (746402920011233027123715161469127755276694977242063711245008470535) (35729796667971344476500143616178308628995950912048608439199922182126653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35729796667971344476500143616178308628995950912048608439199922182126653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (178648983339856722382500718080891543144979754560243042195999610910633265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35729796667971344476500143616178308628995950912048608439199922182126653 + (746402920011233027123715161469127755276694977242063711245008470535 : Int) * 5) * (178648983339856722382500718080891543144979754560243042195999610910633265 : Int) = (35733528682571400641635762191985654267772334386934818757756147224479328 : Int) * 5 * 35729796667971344476500143616178308628995950912048608439199922182126653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082P01LogY ^ 2) * q11EdgeS002G017082P01LogH3)) = N3.frac (35733528682571400641635762191985654267772334386934818757756147224479328) (178648983339856722382500718080891543144979754560243042195999610910633265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (178648983339856722382500718080891543144979754560243042195999610910633265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178648983339856722382500718080891543144979754560243042195999610910633265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35733528682571400641635762191985654267772334386934818757756147224479328 : Int) * 178648983339856722382500718080891543144979754560243042195999610910633265 = (35733528682571400641635762191985654267772334386934818757756147224479328 : Int) * 178648983339856722382500718080891543144979754560243042195999610910633265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082P01LogY ^ 2) * q11EdgeS002G017082P01LogH3)) = q11EdgeS002G017082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P01LogY ^ 2) 2 3 q11EdgeS002G017082P01LogH3 q11EdgeS002G017082P01LogH2 q11EdgeS002G017082P01LogH3_exact hBridge32
theorem q11EdgeS002G017082P01LogH1_exact : hsum (q11EdgeS002G017082P01LogY ^ 2) 1 5 = q11EdgeS002G017082P01LogH1 := by
  have hBridge1 : q11EdgeS002G017082P01LogY = N3.frac (3364488279) (278242395223) := rfl
  have hInt2 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3364488279 : Int) * (3364488279 : Int) * (77418830499432133219729 : Int) = (11319781379528381841 : Int) * 278242395223 * 278242395223 := rfl
  have hBridge6 : (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) = N3.frac (11319781379528381841) (77418830499432133219729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P01LogY ^ 2) = (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) := pow_two q11EdgeS002G017082P01LogY
  have hBridge8 : (q11EdgeS002G017082P01LogY ^ 2) = N3.frac (11319781379528381841) (77418830499432133219729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P01LogH1 = N3.frac (13832008847282060106719962883749760747287164891674322331582655681800365102800885537705566933729) (41492386080252727984345461906441065654204049568488497363990509827843585294997177276460345055555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P01LogH2 = N3.frac (35733528682571400641635762191985654267772334386934818757756147224479328) (178648983339856722382500718080891543144979754560243042195999610910633265) := rfl
  have hInt19 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (178648983339856722382500718080891543144979754560243042195999610910633265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13830795360084242661448487302147021884734683189496165787996836609281195098332392425486781685185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11319781379528381841 : Int) * (35733528682571400641635762191985654267772334386934818757756147224479328 : Int) * (13830795360084242661448487302147021884734683189496165787996836609281195098332392425486781685185 : Int) = (404495732605815090491860534246287517493900726052181195273024173056668156164370739595082848 : Int) * 77418830499432133219729 * 178648983339856722382500718080891543144979754560243042195999610910633265 := rfl
  have hBridge23 : ((q11EdgeS002G017082P01LogY ^ 2) * q11EdgeS002G017082P01LogH2) = N3.frac (404495732605815090491860534246287517493900726052181195273024173056668156164370739595082848) (13830795360084242661448487302147021884734683189496165787996836609281195098332392425486781685185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13830795360084242661448487302147021884734683189496165787996836609281195098332392425486781685185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41492386080252727984345461906441065654204049568488497363990509827843585294997177276460345055555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13830795360084242661448487302147021884734683189496165787996836609281195098332392425486781685185 + (404495732605815090491860534246287517493900726052181195273024173056668156164370739595082848 : Int) * 3) * (41492386080252727984345461906441065654204049568488497363990509827843585294997177276460345055555 : Int) = (13832008847282060106719962883749760747287164891674322331582655681800365102800885537705566933729 : Int) * 3 * 13830795360084242661448487302147021884734683189496165787996836609281195098332392425486781685185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082P01LogY ^ 2) * q11EdgeS002G017082P01LogH2)) = N3.frac (13832008847282060106719962883749760747287164891674322331582655681800365102800885537705566933729) (41492386080252727984345461906441065654204049568488497363990509827843585294997177276460345055555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41492386080252727984345461906441065654204049568488497363990509827843585294997177276460345055555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41492386080252727984345461906441065654204049568488497363990509827843585294997177276460345055555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13832008847282060106719962883749760747287164891674322331582655681800365102800885537705566933729 : Int) * 41492386080252727984345461906441065654204049568488497363990509827843585294997177276460345055555 = (13832008847282060106719962883749760747287164891674322331582655681800365102800885537705566933729 : Int) * 41492386080252727984345461906441065654204049568488497363990509827843585294997177276460345055555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082P01LogY ^ 2) * q11EdgeS002G017082P01LogH2)) = q11EdgeS002G017082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P01LogY ^ 2) 1 4 q11EdgeS002G017082P01LogH2 q11EdgeS002G017082P01LogH1 q11EdgeS002G017082P01LogH2_exact hBridge32
theorem q11EdgeS002G017082P01LogH0_exact : hsum (q11EdgeS002G017082P01LogY ^ 2) 0 6 = q11EdgeS002G017082P01LogH0 := by
  have hBridge1 : q11EdgeS002G017082P01LogY = N3.frac (3364488279) (278242395223) := rfl
  have hInt2 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3364488279 : Int) * (3364488279 : Int) * (77418830499432133219729 : Int) = (11319781379528381841 : Int) * 278242395223 * 278242395223 := rfl
  have hBridge6 : (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) = N3.frac (11319781379528381841) (77418830499432133219729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P01LogY ^ 2) = (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) := pow_two q11EdgeS002G017082P01LogY
  have hBridge8 : (q11EdgeS002G017082P01LogY ^ 2) = N3.frac (11319781379528381841) (77418830499432133219729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P01LogH0 = N3.frac (1070816193426758044198183285498639195337292256769471860470924486908536916763893517309408668336208864748265663660353228) (1070764001654694399097831197974844360992671318855647380912923611357406182971180548752088028347836229147064102509014865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P01LogH1 = N3.frac (13832008847282060106719962883749760747287164891674322331582655681800365102800885537705566933729) (41492386080252727984345461906441065654204049568488497363990509827843585294997177276460345055555) := rfl
  have hInt19 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41492386080252727984345461906441065654204049568488497363990509827843585294997177276460345055555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1070764001654694399097831197974844360992671318855647380912923611357406182971180548752088028347836229147064102509014865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11319781379528381841 : Int) * (13832008847282060106719962883749760747287164891674322331582655681800365102800885537705566933729 : Int) * (1070764001654694399097831197974844360992671318855647380912923611357406182971180548752088028347836229147064102509014865 : Int) = (52191772063645100352087523794834344620937913824479558000875551130733792712968557320639988372635601201561151338363 : Int) * 77418830499432133219729 * 41492386080252727984345461906441065654204049568488497363990509827843585294997177276460345055555 := rfl
  have hBridge23 : ((q11EdgeS002G017082P01LogY ^ 2) * q11EdgeS002G017082P01LogH1) = N3.frac (52191772063645100352087523794834344620937913824479558000875551130733792712968557320639988372635601201561151338363) (1070764001654694399097831197974844360992671318855647380912923611357406182971180548752088028347836229147064102509014865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1070764001654694399097831197974844360992671318855647380912923611357406182971180548752088028347836229147064102509014865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1070764001654694399097831197974844360992671318855647380912923611357406182971180548752088028347836229147064102509014865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1070764001654694399097831197974844360992671318855647380912923611357406182971180548752088028347836229147064102509014865 + (52191772063645100352087523794834344620937913824479558000875551130733792712968557320639988372635601201561151338363 : Int) * 1) * (1070764001654694399097831197974844360992671318855647380912923611357406182971180548752088028347836229147064102509014865 : Int) = (1070816193426758044198183285498639195337292256769471860470924486908536916763893517309408668336208864748265663660353228 : Int) * 1 * 1070764001654694399097831197974844360992671318855647380912923611357406182971180548752088028347836229147064102509014865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082P01LogY ^ 2) * q11EdgeS002G017082P01LogH1)) = N3.frac (1070816193426758044198183285498639195337292256769471860470924486908536916763893517309408668336208864748265663660353228) (1070764001654694399097831197974844360992671318855647380912923611357406182971180548752088028347836229147064102509014865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1070764001654694399097831197974844360992671318855647380912923611357406182971180548752088028347836229147064102509014865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1070764001654694399097831197974844360992671318855647380912923611357406182971180548752088028347836229147064102509014865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1070816193426758044198183285498639195337292256769471860470924486908536916763893517309408668336208864748265663660353228 : Int) * 1070764001654694399097831197974844360992671318855647380912923611357406182971180548752088028347836229147064102509014865 = (1070816193426758044198183285498639195337292256769471860470924486908536916763893517309408668336208864748265663660353228 : Int) * 1070764001654694399097831197974844360992671318855647380912923611357406182971180548752088028347836229147064102509014865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082P01LogY ^ 2) * q11EdgeS002G017082P01LogH1)) = q11EdgeS002G017082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P01LogY ^ 2) 0 5 q11EdgeS002G017082P01LogH1 q11EdgeS002G017082P01LogH0 q11EdgeS002G017082P01LogH1_exact hBridge32
theorem q11EdgeS002G017082P01LogP0_exact : (q11EdgeS002G017082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G017082P01LogP0 := by
  have hBridge1 : q11EdgeS002G017082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G017082P01LogP1_exact : (q11EdgeS002G017082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G017082P01LogP1 := by
  have hBridge1 : q11EdgeS002G017082P01LogP1 = N3.frac (11319781379528381841) (77418830499432133219729) := rfl
  have hBridge2 : q11EdgeS002G017082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082P01LogY = N3.frac (3364488279) (278242395223) := rfl
  have hInt4 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3364488279 : Int) * (3364488279 : Int) * (77418830499432133219729 : Int) = (11319781379528381841 : Int) * 278242395223 * 278242395223 := rfl
  have hBridge8 : (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) = N3.frac (11319781379528381841) (77418830499432133219729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P01LogY ^ 2) = (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) := pow_two q11EdgeS002G017082P01LogY
  have hBridge10 : (q11EdgeS002G017082P01LogY ^ 2) = N3.frac (11319781379528381841) (77418830499432133219729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11319781379528381841 : Int) * (77418830499432133219729 : Int) = (11319781379528381841 : Int) * 1 * 77418830499432133219729 := rfl
  have hBridge15 : (q11EdgeS002G017082P01LogP0 * (q11EdgeS002G017082P01LogY ^ 2)) = N3.frac (11319781379528381841) (77418830499432133219729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11319781379528381841 : Int) * 77418830499432133219729 = (11319781379528381841 : Int) * 77418830499432133219729 := rfl
  have hBridge19 : (q11EdgeS002G017082P01LogP0 * (q11EdgeS002G017082P01LogY ^ 2)) = q11EdgeS002G017082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P01LogY ^ 2) 0 q11EdgeS002G017082P01LogP0 q11EdgeS002G017082P01LogP1 q11EdgeS002G017082P01LogP0_exact hBridge19
theorem q11EdgeS002G017082P01LogP2_exact : (q11EdgeS002G017082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G017082P01LogP2 := by
  have hBridge1 : q11EdgeS002G017082P01LogP2 = N3.frac (128137450480317475490786264847898549281) (5993675315899803085983559886549135352194833441) := rfl
  have hBridge2 : q11EdgeS002G017082P01LogP1 = N3.frac (11319781379528381841) (77418830499432133219729) := rfl
  have hBridge3 : q11EdgeS002G017082P01LogY = N3.frac (3364488279) (278242395223) := rfl
  have hInt4 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3364488279 : Int) * (3364488279 : Int) * (77418830499432133219729 : Int) = (11319781379528381841 : Int) * 278242395223 * 278242395223 := rfl
  have hBridge8 : (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) = N3.frac (11319781379528381841) (77418830499432133219729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P01LogY ^ 2) = (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) := pow_two q11EdgeS002G017082P01LogY
  have hBridge10 : (q11EdgeS002G017082P01LogY ^ 2) = N3.frac (11319781379528381841) (77418830499432133219729) := hBridge9.trans hBridge8
  have hInt11 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5993675315899803085983559886549135352194833441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11319781379528381841 : Int) * (11319781379528381841 : Int) * (5993675315899803085983559886549135352194833441 : Int) = (128137450480317475490786264847898549281 : Int) * 77418830499432133219729 * 77418830499432133219729 := rfl
  have hBridge15 : (q11EdgeS002G017082P01LogP1 * (q11EdgeS002G017082P01LogY ^ 2)) = N3.frac (128137450480317475490786264847898549281) (5993675315899803085983559886549135352194833441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5993675315899803085983559886549135352194833441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5993675315899803085983559886549135352194833441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (128137450480317475490786264847898549281 : Int) * 5993675315899803085983559886549135352194833441 = (128137450480317475490786264847898549281 : Int) * 5993675315899803085983559886549135352194833441 := rfl
  have hBridge19 : (q11EdgeS002G017082P01LogP1 * (q11EdgeS002G017082P01LogY ^ 2)) = q11EdgeS002G017082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P01LogY ^ 2) 1 q11EdgeS002G017082P01LogP1 q11EdgeS002G017082P01LogP2 q11EdgeS002G017082P01LogP1_exact hBridge19
theorem q11EdgeS002G017082P01LogP3_exact : (q11EdgeS002G017082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G017082P01LogP3 := by
  have hBridge1 : q11EdgeS002G017082P01LogP3 = N3.frac (1450487925967337867054727728858498290590023858949324006321) (464023333350277200993508358651666345831116245611020888820778210157489) := rfl
  have hBridge2 : q11EdgeS002G017082P01LogP2 = N3.frac (128137450480317475490786264847898549281) (5993675315899803085983559886549135352194833441) := rfl
  have hBridge3 : q11EdgeS002G017082P01LogY = N3.frac (3364488279) (278242395223) := rfl
  have hInt4 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3364488279 : Int) * (3364488279 : Int) * (77418830499432133219729 : Int) = (11319781379528381841 : Int) * 278242395223 * 278242395223 := rfl
  have hBridge8 : (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) = N3.frac (11319781379528381841) (77418830499432133219729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P01LogY ^ 2) = (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) := pow_two q11EdgeS002G017082P01LogY
  have hBridge10 : (q11EdgeS002G017082P01LogY ^ 2) = N3.frac (11319781379528381841) (77418830499432133219729) := hBridge9.trans hBridge8
  have hInt11 : (5993675315899803085983559886549135352194833441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (464023333350277200993508358651666345831116245611020888820778210157489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (128137450480317475490786264847898549281 : Int) * (11319781379528381841 : Int) * (464023333350277200993508358651666345831116245611020888820778210157489 : Int) = (1450487925967337867054727728858498290590023858949324006321 : Int) * 5993675315899803085983559886549135352194833441 * 77418830499432133219729 := rfl
  have hBridge15 : (q11EdgeS002G017082P01LogP2 * (q11EdgeS002G017082P01LogY ^ 2)) = N3.frac (1450487925967337867054727728858498290590023858949324006321) (464023333350277200993508358651666345831116245611020888820778210157489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (464023333350277200993508358651666345831116245611020888820778210157489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (464023333350277200993508358651666345831116245611020888820778210157489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1450487925967337867054727728858498290590023858949324006321 : Int) * 464023333350277200993508358651666345831116245611020888820778210157489 = (1450487925967337867054727728858498290590023858949324006321 : Int) * 464023333350277200993508358651666345831116245611020888820778210157489 := rfl
  have hBridge19 : (q11EdgeS002G017082P01LogP2 * (q11EdgeS002G017082P01LogY ^ 2)) = q11EdgeS002G017082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P01LogY ^ 2) 2 q11EdgeS002G017082P01LogP2 q11EdgeS002G017082P01LogP3 q11EdgeS002G017082P01LogP2_exact hBridge19
theorem q11EdgeS002G017082P01LogP4_exact : (q11EdgeS002G017082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G017082P01LogP4 := by
  have hBridge1 : q11EdgeS002G017082P01LogP4 = N3.frac (16419206215595813230358578207110780160852285156977590174215702240824385616961) (35924143792426604315450616369213043856453722570119911137654121063068039216447772533731900481) := rfl
  have hBridge2 : q11EdgeS002G017082P01LogP3 = N3.frac (1450487925967337867054727728858498290590023858949324006321) (464023333350277200993508358651666345831116245611020888820778210157489) := rfl
  have hBridge3 : q11EdgeS002G017082P01LogY = N3.frac (3364488279) (278242395223) := rfl
  have hInt4 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3364488279 : Int) * (3364488279 : Int) * (77418830499432133219729 : Int) = (11319781379528381841 : Int) * 278242395223 * 278242395223 := rfl
  have hBridge8 : (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) = N3.frac (11319781379528381841) (77418830499432133219729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P01LogY ^ 2) = (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) := pow_two q11EdgeS002G017082P01LogY
  have hBridge10 : (q11EdgeS002G017082P01LogY ^ 2) = N3.frac (11319781379528381841) (77418830499432133219729) := hBridge9.trans hBridge8
  have hInt11 : (464023333350277200993508358651666345831116245611020888820778210157489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35924143792426604315450616369213043856453722570119911137654121063068039216447772533731900481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1450487925967337867054727728858498290590023858949324006321 : Int) * (11319781379528381841 : Int) * (35924143792426604315450616369213043856453722570119911137654121063068039216447772533731900481 : Int) = (16419206215595813230358578207110780160852285156977590174215702240824385616961 : Int) * 464023333350277200993508358651666345831116245611020888820778210157489 * 77418830499432133219729 := rfl
  have hBridge15 : (q11EdgeS002G017082P01LogP3 * (q11EdgeS002G017082P01LogY ^ 2)) = N3.frac (16419206215595813230358578207110780160852285156977590174215702240824385616961) (35924143792426604315450616369213043856453722570119911137654121063068039216447772533731900481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35924143792426604315450616369213043856453722570119911137654121063068039216447772533731900481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35924143792426604315450616369213043856453722570119911137654121063068039216447772533731900481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16419206215595813230358578207110780160852285156977590174215702240824385616961 : Int) * 35924143792426604315450616369213043856453722570119911137654121063068039216447772533731900481 = (16419206215595813230358578207110780160852285156977590174215702240824385616961 : Int) * 35924143792426604315450616369213043856453722570119911137654121063068039216447772533731900481 := rfl
  have hBridge19 : (q11EdgeS002G017082P01LogP3 * (q11EdgeS002G017082P01LogY ^ 2)) = q11EdgeS002G017082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P01LogY ^ 2) 3 q11EdgeS002G017082P01LogP3 q11EdgeS002G017082P01LogP4 q11EdgeS002G017082P01LogP3_exact hBridge19
theorem q11EdgeS002G017082P01LogP5_exact : (q11EdgeS002G017082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G017082P01LogP5 := by
  have hBridge1 : q11EdgeS002G017082P01LogP5 = N3.frac (185861824785938156403330029788316837298193995601890423734681065247088057397105168599202774005201) (2781205199103102335319042072661933405175769659365317872501100289240016059665404022732696177526847348433932733789649) := rfl
  have hBridge2 : q11EdgeS002G017082P01LogP4 = N3.frac (16419206215595813230358578207110780160852285156977590174215702240824385616961) (35924143792426604315450616369213043856453722570119911137654121063068039216447772533731900481) := rfl
  have hBridge3 : q11EdgeS002G017082P01LogY = N3.frac (3364488279) (278242395223) := rfl
  have hInt4 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3364488279 : Int) * (3364488279 : Int) * (77418830499432133219729 : Int) = (11319781379528381841 : Int) * 278242395223 * 278242395223 := rfl
  have hBridge8 : (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) = N3.frac (11319781379528381841) (77418830499432133219729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P01LogY ^ 2) = (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) := pow_two q11EdgeS002G017082P01LogY
  have hBridge10 : (q11EdgeS002G017082P01LogY ^ 2) = N3.frac (11319781379528381841) (77418830499432133219729) := hBridge9.trans hBridge8
  have hInt11 : (35924143792426604315450616369213043856453722570119911137654121063068039216447772533731900481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2781205199103102335319042072661933405175769659365317872501100289240016059665404022732696177526847348433932733789649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16419206215595813230358578207110780160852285156977590174215702240824385616961 : Int) * (11319781379528381841 : Int) * (2781205199103102335319042072661933405175769659365317872501100289240016059665404022732696177526847348433932733789649 : Int) = (185861824785938156403330029788316837298193995601890423734681065247088057397105168599202774005201 : Int) * 35924143792426604315450616369213043856453722570119911137654121063068039216447772533731900481 * 77418830499432133219729 := rfl
  have hBridge15 : (q11EdgeS002G017082P01LogP4 * (q11EdgeS002G017082P01LogY ^ 2)) = N3.frac (185861824785938156403330029788316837298193995601890423734681065247088057397105168599202774005201) (2781205199103102335319042072661933405175769659365317872501100289240016059665404022732696177526847348433932733789649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2781205199103102335319042072661933405175769659365317872501100289240016059665404022732696177526847348433932733789649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2781205199103102335319042072661933405175769659365317872501100289240016059665404022732696177526847348433932733789649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185861824785938156403330029788316837298193995601890423734681065247088057397105168599202774005201 : Int) * 2781205199103102335319042072661933405175769659365317872501100289240016059665404022732696177526847348433932733789649 = (185861824785938156403330029788316837298193995601890423734681065247088057397105168599202774005201 : Int) * 2781205199103102335319042072661933405175769659365317872501100289240016059665404022732696177526847348433932733789649 := rfl
  have hBridge19 : (q11EdgeS002G017082P01LogP4 * (q11EdgeS002G017082P01LogY ^ 2)) = q11EdgeS002G017082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P01LogY ^ 2) 4 q11EdgeS002G017082P01LogP4 q11EdgeS002G017082P01LogP5 q11EdgeS002G017082P01LogP4_exact hBridge19
theorem q11EdgeS002G017082P01LogP6_exact : (q11EdgeS002G017082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G017082P01LogP6 := by
  have hBridge1 : q11EdgeS002G017082P01LogP6 = N3.frac (2103915223377029417052018318781841706270404752526804325161535124061072302900131803670507172484281681813354047955041) (215317653893502477680531437425657860670232215412383298346495180874552125629358206004626226963991316598570038934245967529795179054182785121) := rfl
  have hBridge2 : q11EdgeS002G017082P01LogP5 = N3.frac (185861824785938156403330029788316837298193995601890423734681065247088057397105168599202774005201) (2781205199103102335319042072661933405175769659365317872501100289240016059665404022732696177526847348433932733789649) := rfl
  have hBridge3 : q11EdgeS002G017082P01LogY = N3.frac (3364488279) (278242395223) := rfl
  have hInt4 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3364488279 : Int) * (3364488279 : Int) * (77418830499432133219729 : Int) = (11319781379528381841 : Int) * 278242395223 * 278242395223 := rfl
  have hBridge8 : (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) = N3.frac (11319781379528381841) (77418830499432133219729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P01LogY ^ 2) = (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) := pow_two q11EdgeS002G017082P01LogY
  have hBridge10 : (q11EdgeS002G017082P01LogY ^ 2) = N3.frac (11319781379528381841) (77418830499432133219729) := hBridge9.trans hBridge8
  have hInt11 : (2781205199103102335319042072661933405175769659365317872501100289240016059665404022732696177526847348433932733789649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (215317653893502477680531437425657860670232215412383298346495180874552125629358206004626226963991316598570038934245967529795179054182785121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (185861824785938156403330029788316837298193995601890423734681065247088057397105168599202774005201 : Int) * (11319781379528381841 : Int) * (215317653893502477680531437425657860670232215412383298346495180874552125629358206004626226963991316598570038934245967529795179054182785121 : Int) = (2103915223377029417052018318781841706270404752526804325161535124061072302900131803670507172484281681813354047955041 : Int) * 2781205199103102335319042072661933405175769659365317872501100289240016059665404022732696177526847348433932733789649 * 77418830499432133219729 := rfl
  have hBridge15 : (q11EdgeS002G017082P01LogP5 * (q11EdgeS002G017082P01LogY ^ 2)) = N3.frac (2103915223377029417052018318781841706270404752526804325161535124061072302900131803670507172484281681813354047955041) (215317653893502477680531437425657860670232215412383298346495180874552125629358206004626226963991316598570038934245967529795179054182785121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (215317653893502477680531437425657860670232215412383298346495180874552125629358206004626226963991316598570038934245967529795179054182785121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (215317653893502477680531437425657860670232215412383298346495180874552125629358206004626226963991316598570038934245967529795179054182785121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2103915223377029417052018318781841706270404752526804325161535124061072302900131803670507172484281681813354047955041 : Int) * 215317653893502477680531437425657860670232215412383298346495180874552125629358206004626226963991316598570038934245967529795179054182785121 = (2103915223377029417052018318781841706270404752526804325161535124061072302900131803670507172484281681813354047955041 : Int) * 215317653893502477680531437425657860670232215412383298346495180874552125629358206004626226963991316598570038934245967529795179054182785121 := rfl
  have hBridge19 : (q11EdgeS002G017082P01LogP5 * (q11EdgeS002G017082P01LogY ^ 2)) = q11EdgeS002G017082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P01LogY ^ 2) 5 q11EdgeS002G017082P01LogP5 q11EdgeS002G017082P01LogP6 q11EdgeS002G017082P01LogP5_exact hBridge19
def q11EdgeS002G017082P01LogPositive : QI := ⟨((775419253283 : Rat) / 549755813888), ((193854813321 : Rat) / 137438953472)⟩
theorem q11EdgeS002G017082P01LogPositive_exact : logPos q11EdgeS002G017082P01LogArgument q11EdgeS002G017082P01LogK = q11EdgeS002G017082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G017082P01LogArgument q11EdgeS002G017082P01LogK q11EdgeS002G017082P01LogDown q11EdgeS002G017082P01LogUp q11EdgeS002G017082P01LogY q11EdgeS002G017082P01LogH0 q11EdgeS002G017082P01LogP6 q11EdgeS002G017082P01LogPositive
    q11EdgeS002G017082P01LogDown_exact q11EdgeS002G017082P01LogUp_exact q11EdgeS002G017082P01LogY_exact q11EdgeS002G017082P01LogH0_exact q11EdgeS002G017082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P01LogDown = N3.frac (140803441751) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G017082P01LogUp = N3.frac (1126427534009) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G017082P01LogY = N3.frac (3364488279) (278242395223) := rfl
  have hBridge7 : q11EdgeS002G017082P01LogH0 = N3.frac (1070816193426758044198183285498639195337292256769471860470924486908536916763893517309408668336208864748265663660353228) (1070764001654694399097831197974844360992671318855647380912923611357406182971180548752088028347836229147064102509014865) := rfl
  have hBridge8 : q11EdgeS002G017082P01LogP6 = N3.frac (2103915223377029417052018318781841706270404752526804325161535124061072302900131803670507172484281681813354047955041) (215317653893502477680531437425657860670232215412383298346495180874552125629358206004626226963991316598570038934245967529795179054182785121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (140803441751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140803441750 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G017082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (278242395223 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278242395222 rfl
  have hInt15 : (0 : Int) * 278242395223 ≤ (3364488279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3364488279 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G017082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1070764001654694399097831197974844360992671318855647380912923611357406182971180548752088028347836229147064102509014865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (297931940538966504967063242829056201903235737707569690645498518019715862670411070664768496630045475787215402200429099987711989895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3364488279 : Int) * (1070816193426758044198183285498639195337292256769471860470924486908536916763893517309408668336208864748265663660353228 : Int) * (297931940538966504967063242829056201903235737707569690645498518019715862670411070664768496630045475787215402200429099987711989895 : Int) = (3602748531747724284673751617153882243162311249498346479574748856497861401490918349391589081038173156741436110963414672605814612 : Int) * 278242395223 * 1070764001654694399097831197974844360992671318855647380912923611357406182971180548752088028347836229147064102509014865 := rfl
  have hBridge21 : (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogH0) = N3.frac (3602748531747724284673751617153882243162311249498346479574748856497861401490918349391589081038173156741436110963414672605814612) (297931940538966504967063242829056201903235737707569690645498518019715862670411070664768496630045475787215402200429099987711989895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (297931940538966504967063242829056201903235737707569690645498518019715862670411070664768496630045475787215402200429099987711989895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (297931940538966504967063242829056201903235737707569690645498518019715862670411070664768496630045475787215402200429099987711989895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3602748531747724284673751617153882243162311249498346479574748856497861401490918349391589081038173156741436110963414672605814612 : Int) * (297931940538966504967063242829056201903235737707569690645498518019715862670411070664768496630045475787215402200429099987711989895 : Int) = (7205497063495448569347503234307764486324622498996692959149497712995722802981836698783178162076346313482872221926829345211629224 : Int) * 1 * 297931940538966504967063242829056201903235737707569690645498518019715862670411070664768496630045475787215402200429099987711989895 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogH0)) = N3.frac (7205497063495448569347503234307764486324622498996692959149497712995722802981836698783178162076346313482872221926829345211629224) (297931940538966504967063242829056201903235737707569690645498518019715862670411070664768496630045475787215402200429099987711989895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (215317653893502477680531437425657860670232215412383298346495180874552125629358206004626226963991316598570038934245967529795179054182785121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (59910499753125041146516164544866188149383419751959225626889834513762003322478633566977462409306171302559444809788964206919295238633977828920165876983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3364488279 : Int) * (2103915223377029417052018318781841706270404752526804325161535124061072302900131803670507172484281681813354047955041 : Int) * (59910499753125041146516164544866188149383419751959225626889834513762003322478633566977462409306171302559444809788964206919295238633977828920165876983 : Int) = (7078598109061682271509718366834791978780137594462328785332489706550288643279031161004550559808797030195437160021939363464439 : Int) * 278242395223 * 215317653893502477680531437425657860670232215412383298346495180874552125629358206004626226963991316598570038934245967529795179054182785121 := rfl
  have hBridge31 : (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogP6) = N3.frac (7078598109061682271509718366834791978780137594462328785332489706550288643279031161004550559808797030195437160021939363464439) (59910499753125041146516164544866188149383419751959225626889834513762003322478633566977462409306171302559444809788964206919295238633977828920165876983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (278242395223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3364488279 : Int) * (3364488279 : Int) * (77418830499432133219729 : Int) = (11319781379528381841 : Int) * 278242395223 * 278242395223 := rfl
  have hBridge36 : (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) = N3.frac (11319781379528381841) (77418830499432133219729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G017082P01LogY ^ 2) = (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogY) := pow_two q11EdgeS002G017082P01LogY
  have hBridge38 : (q11EdgeS002G017082P01LogY ^ 2) = N3.frac (11319781379528381841) (77418830499432133219729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 77418830499432133219729 - (11319781379528381841 : Int) * 1) * (77418830499432133219729 : Int) = (77407510718052604837888 : Int) * 1 * 77418830499432133219729 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G017082P01LogY ^ 2)) = N3.frac (77407510718052604837888) (77418830499432133219729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (59910499753125041146516164544866188149383419751959225626889834513762003322478633566977462409306171302559444809788964206919295238633977828920165876983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (77418830499432133219729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (59901739949403275561856254011986646491733918040198696860826300426989975414524240139461095670196448589570282466930521134840519006190159809429767192576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (77407510718052604837888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (7078598109061682271509718366834791978780137594462328785332489706550288643279031161004550559808797030195437160021939363464439 : Int) * 77418830499432133219729 * (59901739949403275561856254011986646491733918040198696860826300426989975414524240139461095670196448589570282466930521134840519006190159809429767192576 : Int) = (7078598109061682271509718366834791978780137594462328785332489706550288643279031161004550559808797030195437160021939363464439 : Int) * 59910499753125041146516164544866188149383419751959225626889834513762003322478633566977462409306171302559444809788964206919295238633977828920165876983 * (77407510718052604837888 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogP6) / ((1 : Rat) - (q11EdgeS002G017082P01LogY ^ 2))) = N3.frac (7078598109061682271509718366834791978780137594462328785332489706550288643279031161004550559808797030195437160021939363464439) (59901739949403275561856254011986646491733918040198696860826300426989975414524240139461095670196448589570282466930521134840519006190159809429767192576) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (59901739949403275561856254011986646491733918040198696860826300426989975414524240139461095670196448589570282466930521134840519006190159809429767192576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (29950869974701637780928127005993323245866959020099348430413150213494987707262120069730547835098224294785141233465260567420259503095079904714883596288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (7078598109061682271509718366834791978780137594462328785332489706550288643279031161004550559808797030195437160021939363464439 : Int) * (29950869974701637780928127005993323245866959020099348430413150213494987707262120069730547835098224294785141233465260567420259503095079904714883596288 : Int) = (7078598109061682271509718366834791978780137594462328785332489706550288643279031161004550559808797030195437160021939363464439 : Int) * 1 * 59901739949403275561856254011986646491733918040198696860826300426989975414524240139461095670196448589570282466930521134840519006190159809429767192576 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogP6) / ((1 : Rat) - (q11EdgeS002G017082P01LogY ^ 2)))) = N3.frac (7078598109061682271509718366834791978780137594462328785332489706550288643279031161004550559808797030195437160021939363464439) (29950869974701637780928127005993323245866959020099348430413150213494987707262120069730547835098224294785141233465260567420259503095079904714883596288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G017082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G017082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G017082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G017082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1126427534009 : Int) * 137438953472 - (140803441751 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS002G017082P01LogUp - q11EdgeS002G017082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1126427534008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (140803441751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1126427534008 : Int) = (1 : Int) * 1099511627776 * (140803441751 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G017082P01LogUp - q11EdgeS002G017082P01LogDown) / q11EdgeS002G017082P01LogDown) = N3.frac (1) (1126427534008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (297931940538966504967063242829056201903235737707569690645498518019715862670411070664768496630045475787215402200429099987711989895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (29950869974701637780928127005993323245866959020099348430413150213494987707262120069730547835098224294785141233465260567420259503095079904714883596288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (235328264086941439707292426475661825503240392300780594810389037391746331985630943405025732990057476601883252548655618744016324667175627822759799685120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((7205497063495448569347503234307764486324622498996692959149497712995722802981836698783178162076346313482872221926829345211629224 : Int) * 29950869974701637780928127005993323245866959020099348430413150213494987707262120069730547835098224294785141233465260567420259503095079904714883596288 - (7078598109061682271509718366834791978780137594462328785332489706550288643279031161004550559808797030195437160021939363464439 : Int) * 297931940538966504967063242829056201903235737707569690645498518019715862670411070664768496630045475787215402200429099987711989895) * (235328264086941439707292426475661825503240392300780594810389037391746331985630943405025732990057476601883252548655618744016324667175627822759799685120 : Int) = (5691424399708372506948028678268268716571655445570926347465293246457646276534261095430600019380826241992741774608107931626652447603178621255826690009 : Int) * 297931940538966504967063242829056201903235737707569690645498518019715862670411070664768496630045475787215402200429099987711989895 * 29950869974701637780928127005993323245866959020099348430413150213494987707262120069730547835098224294785141233465260567420259503095079904714883596288 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogP6) / ((1 : Rat) - (q11EdgeS002G017082P01LogY ^ 2))))) = N3.frac (5691424399708372506948028678268268716571655445570926347465293246457646276534261095430600019380826241992741774608107931626652447603178621255826690009) (235328264086941439707292426475661825503240392300780594810389037391746331985630943405025732990057476601883252548655618744016324667175627822759799685120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G017082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (235328264086941439707292426475661825503240392300780594810389037391746331985630943405025732990057476601883252548655618744016324667175627822759799685120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (22442652138418334933022730491224463033985175352171000939406303157019265364230245914938519762998340282619786505570947527314789263455927641178112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5691424399708372506948028678268268716571655445570926347465293246457646276534261095430600019380826241992741774608107931626652447603178621255826690009 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 235328264086941439707292426475661825503240392300780594810389037391746331985630943405025732990057476601883252548655618744016324667175627822759799685120) * (22442652138418334933022730491224463033985175352171000939406303157019265364230245914938519762998340282619786505570947527314789263455927641178112000000000000000000000 : Int) = (31654898635441566021051730848723559378380617181669663900045299012368191226561966322959405376830762992376840286462452785997525754129909540894354778062207418661777033 : Int) * 235328264086941439707292426475661825503240392300780594810389037391746331985630943405025732990057476601883252548655618744016324667175627822759799685120 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogP6) / ((1 : Rat) - (q11EdgeS002G017082P01LogY ^ 2))))) + ((q11EdgeS002G017082P01LogK : Rat) * L2.lo)) = N3.frac (31654898635441566021051730848723559378380617181669663900045299012368191226561966322959405376830762992376840286462452785997525754129909540894354778062207418661777033) (22442652138418334933022730491224463033985175352171000939406303157019265364230245914938519762998340282619786505570947527314789263455927641178112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (297931940538966504967063242829056201903235737707569690645498518019715862670411070664768496630045475787215402200429099987711989895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (29950869974701637780928127005993323245866959020099348430413150213494987707262120069730547835098224294785141233465260567420259503095079904714883596288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1647297848608590077951046985329632778522682746105464163672723261742224323899416603835180130930402336213182767840589331208114272670229394759318597795840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((7205497063495448569347503234307764486324622498996692959149497712995722802981836698783178162076346313482872221926829345211629224 : Int) * 29950869974701637780928127005993323245866959020099348430413150213494987707262120069730547835098224294785141233465260567420259503095079904714883596288 + (7078598109061682271509718366834791978780137594462328785332489706550288643279031161004550559808797030195437160021939363464439 : Int) * 297931940538966504967063242829056201903235737707569690645498518019715862670411070664768496630045475787215402200429099987711989895) * (1647297848608590077951046985329632778522682746105464163672723261742224323899416603835180130930402336213182767840589331208114272670229394759318597795840 : Int) = (39839970797958607548636979393669877801051454188016836259374718540338914791906214241881920667416544387376902922818334489059888631309852762120767918353 : Int) * 297931940538966504967063242829056201903235737707569690645498518019715862670411070664768496630045475787215402200429099987711989895 * 29950869974701637780928127005993323245866959020099348430413150213494987707262120069730547835098224294785141233465260567420259503095079904714883596288 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogP6) / ((1 : Rat) - (q11EdgeS002G017082P01LogY ^ 2))))) = N3.frac (39839970797958607548636979393669877801051454188016836259374718540338914791906214241881920667416544387376902922818334489059888631309852762120767918353) (1647297848608590077951046985329632778522682746105464163672723261742224323899416603835180130930402336213182767840589331208114272670229394759318597795840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1647297848608590077951046985329632778522682746105464163672723261742224323899416603835180130930402336213182767840589331208114272670229394759318597795840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1126427534008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1647297848608590077951046985329632778522682746105464163672723261742224323899416603835180130930402336213182767840589331208114272670229394759318597795840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((39839970797958607548636979393669877801051454188016836259374718540338914791906214241881920667416544387376902922818334489059888631309852762120767918353 : Int) * 1126427534008 + (1 : Int) * 1647297848608590077951046985329632778522682746105464163672723261742224323899416603835180130930402336213182767840589331208114272670229394759318597795840) * (1647297848608590077951046985329632778522682746105464163672723261742224323899416603835180130930402336213182767840589331208114272670229394759318597795840 : Int) = (39839970799421016624121182539353258584039457508840116773697513778011204237061810028604026696424002298733624670817020211755122256011495046082033602833 : Int) * 1647297848608590077951046985329632778522682746105464163672723261742224323899416603835180130930402336213182767840589331208114272670229394759318597795840 * 1126427534008 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogP6) / ((1 : Rat) - (q11EdgeS002G017082P01LogY ^ 2))))) + ((q11EdgeS002G017082P01LogUp - q11EdgeS002G017082P01LogDown) / q11EdgeS002G017082P01LogDown)) = N3.frac (39839970799421016624121182539353258584039457508840116773697513778011204237061810028604026696424002298733624670817020211755122256011495046082033602833) (1647297848608590077951046985329632778522682746105464163672723261742224323899416603835180130930402336213182767840589331208114272670229394759318597795840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G017082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1647297848608590077951046985329632778522682746105464163672723261742224323899416603835180130930402336213182767840589331208114272670229394759318597795840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (157098564968928344531159113438571241237896227465197006575844122099134857549611721404569638340988381978338505538996632691203524844191493488246784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((39839970799421016624121182539353258584039457508840116773697513778011204237061810028604026696424002298733624670817020211755122256011495046082033602833 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1647297848608590077951046985329632778522682746105464163672723261742224323899416603835180130930402336213182767840589331208114272670229394759318597795840) * (157098564968928344531159113438571241237896227465197006575844122099134857549611721404569638340988381978338505538996632691203524844191493488246784000000000000000000000 : Int) = (221584290448230428345213256677520123256309351567511974568773154120304851768446756059505269706502498750407450687947919067373736402497015498390789243832155535284714049 : Int) * 1647297848608590077951046985329632778522682746105464163672723261742224323899416603835180130930402336213182767840589331208114272670229394759318597795840 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogP6) / ((1 : Rat) - (q11EdgeS002G017082P01LogY ^ 2))))) + ((q11EdgeS002G017082P01LogUp - q11EdgeS002G017082P01LogDown) / q11EdgeS002G017082P01LogDown)) + ((q11EdgeS002G017082P01LogK : Rat) * L2.hi)) = N3.frac (221584290448230428345213256677520123256309351567511974568773154120304851768446756059505269706502498750407450687947919067373736402497015498390789243832155535284714049) (157098564968928344531159113438571241237896227465197006575844122099134857549611721404569638340988381978338505538996632691203524844191493488246784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (22442652138418334933022730491224463033985175352171000939406303157019265364230245914938519762998340282619786505570947527314789263455927641178112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1550838506566 : Int) * 22442652138418334933022730491224463033985175352171000939406303157019265364230245914938519762998340282619786505570947527314789263455927641178112000000000000000000000 ≤ (31654898635441566021051730848723559378380617181669663900045299012368191226561966322959405376830762992376840286462452785997525754129909540894354778062207418661777033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13700599455801077840216963653020453760617461535377030506786594608704988998212868493216583585572272270497497019267448328856850871562521988937501880553585146601668608 rfl
  have hInt114 : (31654898635441566021051730848723559378380617181669663900045299012368191226561966322959405376830762992376840286462452785997525754129909540894354778062207418661777033 : Int) * 1099511627776 < ((1550838506566 : Int)+1) * 22442652138418334933022730491224463033985175352171000939406303157019265364230245914938519762998340282619786505570947527314789263455927641178112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8742052682617257092805766838204009273367713816793970432619708548314276366017377421721936177426068012122289486303499198457938391893405652240610119446414853398331391 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogP6) / ((1 : Rat) - (q11EdgeS002G017082P01LogY ^ 2))))) + ((q11EdgeS002G017082P01LogK : Rat) * L2.lo))) = N3.frac (1550838506566) 1099511627776 := root129_rdn_cert (1550838506566 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (157098564968928344531159113438571241237896227465197006575844122099134857549611721404569638340988381978338505538996632691203524844191493488246784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1550838506568 : Int)-1) * 157098564968928344531159113438571241237896227465197006575844122099134857549611721404569638340988381978338505538996632691203524844191493488246784000000000000000000000 < (221584290448230428345213256677520123256309351567511974568773154120304851768446756059505269706502498750407450687947919067373736402497015498390789243832155535284714049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92150337440716624828688372926379037156694669962709612498605296303157856392585078156738362887677175055872296412080178048422695739608724350614972731704547626685825023 rfl
  have hInt118 : (221584290448230428345213256677520123256309351567511974568773154120304851768446756059505269706502498750407450687947919067373736402497015498390789243832155535284714049 : Int) * 1099511627776 ≤ (1550838506568 : Int) * 157098564968928344531159113438571241237896227465197006575844122099134857549611721404569638340988381978338505538996632691203524844191493488246784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64948227528211719702470740512192204081201557502487394077238825795977001157026643247831275453311206922466209126916454642780829104582769137631811268295452373314174976 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogP6) / ((1 : Rat) - (q11EdgeS002G017082P01LogY ^ 2))))) + ((q11EdgeS002G017082P01LogUp - q11EdgeS002G017082P01LogDown) / q11EdgeS002G017082P01LogDown)) + ((q11EdgeS002G017082P01LogK : Rat) * L2.hi))) = N3.frac (1550838506568) 1099511627776 := root129_rup_cert (1550838506568 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G017082P01LogPositive.lo = N3.frac (775419253283) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G017082P01LogPositive.hi = N3.frac (193854813321) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1550838506566 : Int) * 549755813888 = (775419253283 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogP6) / ((1 : Rat) - (q11EdgeS002G017082P01LogY ^ 2))))) + ((q11EdgeS002G017082P01LogK : Rat) * L2.lo))) = q11EdgeS002G017082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1550838506568 : Int) * 137438953472 = (193854813321 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082P01LogY * q11EdgeS002G017082P01LogP6) / ((1 : Rat) - (q11EdgeS002G017082P01LogY ^ 2))))) + ((q11EdgeS002G017082P01LogUp - q11EdgeS002G017082P01LogDown) / q11EdgeS002G017082P01LogDown)) + ((q11EdgeS002G017082P01LogK : Rat) * L2.hi))) = q11EdgeS002G017082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G017082P01LogValue : QI := ⟨((775419253283 : Rat) / 549755813888), ((193854813321 : Rat) / 137438953472)⟩
theorem q11EdgeS002G017082P01LogValue_exact : logI q11EdgeS002G017082P01LogArgument = q11EdgeS002G017082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G017082P01LogArgument q11EdgeS002G017082P01LogK q11EdgeS002G017082P01LogPositive q11EdgeS002G017082P01LogValue q11EdgeS002G017082P01LogK_exact q11EdgeS002G017082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P01LogArgument = N3.frac (101173180600305171320866456231488925589249) (24688913651909291369707167122382006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24688913651909291369707167122382006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24688913651909291369707167122382006249999 rfl
  have hInt7 : (0 : Int) * 24688913651909291369707167122382006250000 < (101173180600305171320866456231488925589249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101173180600305171320866456231488925589248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G017082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082P01LogPositive.lo = N3.frac (775419253283) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G017082P01LogPositive.hi = N3.frac (193854813321) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G017082P01LogValue.lo = N3.frac (775419253283) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G017082P01LogValue.hi = N3.frac (193854813321) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (775419253283 : Int) * 549755813888 = (775419253283 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G017082P01LogPositive.lo = q11EdgeS002G017082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (193854813321 : Int) * 137438953472 = (193854813321 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G017082P01LogPositive.hi = q11EdgeS002G017082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G017082P01AtanMagnitude : Rat := ((316945616972157767807 : Rat) / 26807769068750000000)
def q11EdgeS002G017082P01AtanReduced : Rat := ((26807769068750000000 : Rat) / 316945616972157767807)
def q11EdgeS002G017082P01AtanRatio : Rat := ((26807769068750000000 : Rat) / 316945616972157767807)
def q11EdgeS002G017082P01AtanDown : Rat := ((92998458497 : Rat) / 1099511627776)
def q11EdgeS002G017082P01AtanUp : Rat := ((46499229249 : Rat) / 549755813888)
def q11EdgeS002G017082P01AtanIndex : Nat := 0
theorem q11EdgeS002G017082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G017082P01AtanArgument = q11EdgeS002G017082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G017082P01AtanArgument = N3.frac (316945616972157767807) (26807769068750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26807769068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26807769068749999999 rfl
  have hInt5 : (0 : Int) * 26807769068750000000 ≤ (316945616972157767807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316945616972157767807 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G017082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G017082P01AtanMagnitude = N3.frac (316945616972157767807) (26807769068750000000) := rfl
  have hInt8 : (26807769068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26807769068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316945616972157767807 : Int) * 26807769068750000000 = (316945616972157767807 : Int) * 26807769068750000000 := rfl
  have hBridge11 : q11EdgeS002G017082P01AtanArgument = q11EdgeS002G017082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G017082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G017082P01AtanMagnitude = q11EdgeS002G017082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G017082P01AtanMagnitude = N3.frac (316945616972157767807) (26807769068750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26807769068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26807769068749999999 rfl
  have hInt5 : (1 : Int) * 26807769068750000000 < (316945616972157767807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290137847903407767806 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G017082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (26807769068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (316945616972157767807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316945616972157767807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 26807769068750000000 * (316945616972157767807 : Int) = (26807769068750000000 : Int) * 1 * (316945616972157767807 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G017082P01AtanMagnitude) = N3.frac (26807769068750000000) (316945616972157767807) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G017082P01AtanReduced = N3.frac (26807769068750000000) (316945616972157767807) := rfl
  have hInt14 : (316945616972157767807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (316945616972157767807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (26807769068750000000 : Int) * 316945616972157767807 = (26807769068750000000 : Int) * 316945616972157767807 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G017082P01AtanMagnitude) = q11EdgeS002G017082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G017082P01AtanIndex_exact : atIdx q11EdgeS002G017082P01AtanReduced = q11EdgeS002G017082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G017082P01AtanReduced = N3.frac (26807769068750000000) (316945616972157767807) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (316945616972157767807 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316945616972157767806 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (26807769068750000000 : Int) * 8 < (1 : Int) * 316945616972157767807 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102483464422157767806 rfl
  have hBridge13 : q11EdgeS002G017082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G017082P01AtanIndex]
theorem q11EdgeS002G017082P01AtanRatio_exact : (q11EdgeS002G017082P01AtanReduced - (q11EdgeS002G017082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G017082P01AtanReduced * ((q11EdgeS002G017082P01AtanIndex : Rat) / 4)) = q11EdgeS002G017082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G017082P01AtanReduced = N3.frac (26807769068750000000) (316945616972157767807) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G017082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G017082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G017082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G017082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (316945616972157767807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (316945616972157767807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((26807769068750000000 : Int) * 1 - (0 : Int) * 316945616972157767807) * (316945616972157767807 : Int) = (26807769068750000000 : Int) * 316945616972157767807 * 1 := rfl
  have hBridge16 : (q11EdgeS002G017082P01AtanReduced - ((q11EdgeS002G017082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (26807769068750000000) (316945616972157767807) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (316945616972157767807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26807769068750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 316945616972157767807 * 1 := rfl
  have hBridge22 : (q11EdgeS002G017082P01AtanReduced * ((q11EdgeS002G017082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G017082P01AtanReduced * ((q11EdgeS002G017082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (316945616972157767807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (316945616972157767807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (26807769068750000000 : Int) * 1 * (316945616972157767807 : Int) = (26807769068750000000 : Int) * 316945616972157767807 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082P01AtanReduced - ((q11EdgeS002G017082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082P01AtanReduced * ((q11EdgeS002G017082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (26807769068750000000) (316945616972157767807) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G017082P01AtanRatio = N3.frac (26807769068750000000) (316945616972157767807) := rfl
  have hInt35 : (316945616972157767807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (316945616972157767807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (26807769068750000000 : Int) * 316945616972157767807 = (26807769068750000000 : Int) * 316945616972157767807 := rfl
  have hBridge38 : ((q11EdgeS002G017082P01AtanReduced - ((q11EdgeS002G017082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082P01AtanReduced * ((q11EdgeS002G017082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G017082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G017082P01AtanDown_exact : rdn q11EdgeS002G017082P01AtanRatio = q11EdgeS002G017082P01AtanDown := by
  have hBridge1 : q11EdgeS002G017082P01AtanRatio = N3.frac (26807769068750000000) (316945616972157767807) := rfl
  have hInt2 : 0 < (316945616972157767807 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (92998458497 : Int) * 316945616972157767807 ≤ (26807769068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33143179664547793921 rfl
  have hInt4 : (26807769068750000000 : Int) * 1099511627776 < ((92998458497 : Int)+1) * 316945616972157767807 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283802437307609973885 rfl
  have hBridge5 : (rdn q11EdgeS002G017082P01AtanRatio) = N3.frac (92998458497) 1099511627776 := root129_rdn_cert (92998458497 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082P01AtanDown = N3.frac (92998458497) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92998458497 : Int) * 1099511627776 = (92998458497 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G017082P01AtanRatio) = q11EdgeS002G017082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G017082P01AtanUp_exact : rup q11EdgeS002G017082P01AtanRatio = q11EdgeS002G017082P01AtanUp := by
  have hBridge1 : q11EdgeS002G017082P01AtanRatio = N3.frac (26807769068750000000) (316945616972157767807) := rfl
  have hInt2 : 0 < (316945616972157767807 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((92998458498 : Int)-1) * 316945616972157767807 < (26807769068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33143179664547793920 rfl
  have hInt4 : (26807769068750000000 : Int) * 1099511627776 ≤ (92998458498 : Int) * 316945616972157767807 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 283802437307609973886 rfl
  have hBridge5 : (rup q11EdgeS002G017082P01AtanRatio) = N3.frac (92998458498) 1099511627776 := root129_rup_cert (92998458498 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082P01AtanUp = N3.frac (46499229249) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92998458498 : Int) * 549755813888 = (46499229249 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G017082P01AtanRatio) = q11EdgeS002G017082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G017082P01AtanH0 : Rat := ((1275178573052647211548106878807289570684749595678184024057889757031030170896029152894345747514394282855539386213809075005139 : Rat) / (495 * 2 ^ 400))
def q11EdgeS002G017082P01AtanH1 : Rat := ((350932734283397431089574183058180497155203320363028300045085221797484822551287022714673964248536109 : Rat) / (495 * 2 ^ 320))
def q11EdgeS002G017082P01AtanH2 : Rat := ((174028967585601194472091568050462439425505123624772866887846465513185128659 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G017082P01AtanH3 : Rat := ((143888289245829329912266922297725319794350920797759 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G017082P01AtanH4 : Rat := ((13220345596215556838276855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G017082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082P01AtanP1 : Rat := ((8648713282818231499009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G017082P01AtanP2 : Rat := ((74800241448396510791129319061046515167982081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G017082P01AtanP3 : Rat := ((646925841772757734168253079886919751788430611568873475578281257729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G017082P01AtanP4 : Rat := ((5595076120738415342530578345523697970735498460928636673938965705620344283213409537090561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G017082P01AtanP5 : Rat := ((48390209163809435941918046685762431196334123383651936375982686759432985525525362423040978278514628511614754049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G017082P01AtanP6 : Rat := ((418513044753391175729257634130223984182666721073849978761803891883979409516127100333449028595315782896761247395742889590634122237441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G017082P01AtanH6_exact : hsum (-q11EdgeS002G017082P01AtanDown ^ 2) 6 0 = q11EdgeS002G017082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G017082P01AtanDown = N3.frac (92998458497) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92998458497 : Int) * (92998458497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648713282818231499009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P01AtanDown ^ 2) = (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) := pow_two q11EdgeS002G017082P01AtanDown
  have hBridge8 : (q11EdgeS002G017082P01AtanDown ^ 2) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P01AtanDown ^ 2)) = N3.frac (-8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G017082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G017082P01AtanH5_exact : hsum (-q11EdgeS002G017082P01AtanDown ^ 2) 5 1 = q11EdgeS002G017082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G017082P01AtanDown = N3.frac (92998458497) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92998458497 : Int) * (92998458497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648713282818231499009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P01AtanDown ^ 2) = (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) := pow_two q11EdgeS002G017082P01AtanDown
  have hBridge8 : (q11EdgeS002G017082P01AtanDown ^ 2) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P01AtanDown ^ 2)) = N3.frac (-8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8648713282818231499009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P01AtanDown ^ 2)) * q11EdgeS002G017082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082P01AtanDown ^ 2)) * q11EdgeS002G017082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082P01AtanDown ^ 2)) * q11EdgeS002G017082P01AtanH6)) = q11EdgeS002G017082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P01AtanDown ^ 2) 5 0 q11EdgeS002G017082P01AtanH6 q11EdgeS002G017082P01AtanH5 q11EdgeS002G017082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_165cd73ca9fa062e : q11EdgeS002G017082P01AtanH4 = N3.frac (13220345596215556838276855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G017082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P01AtanH4_exact : hsum (-q11EdgeS002G017082P01AtanDown ^ 2) 4 2 = q11EdgeS002G017082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G017082P01AtanDown = N3.frac (92998458497) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92998458497 : Int) * (92998458497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648713282818231499009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P01AtanDown ^ 2) = (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) := pow_two q11EdgeS002G017082P01AtanDown
  have hBridge8 : (q11EdgeS002G017082P01AtanDown ^ 2) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P01AtanDown ^ 2)) = N3.frac (-8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P01AtanH4 = N3.frac (13220345596215556838276855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_165cd73ca9fa062e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8648713282818231499009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8648713282818231499009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P01AtanDown ^ 2)) * q11EdgeS002G017082P01AtanH5) = N3.frac (-8648713282818231499009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8648713282818231499009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13220345596215556838276855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082P01AtanDown ^ 2)) * q11EdgeS002G017082P01AtanH5)) = N3.frac (13220345596215556838276855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13220345596215556838276855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13220345596215556838276855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082P01AtanDown ^ 2)) * q11EdgeS002G017082P01AtanH5)) = q11EdgeS002G017082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P01AtanDown ^ 2) 4 1 q11EdgeS002G017082P01AtanH5 q11EdgeS002G017082P01AtanH4 q11EdgeS002G017082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9980c019a20d568a : q11EdgeS002G017082P01AtanH3 = N3.frac (143888289245829329912266922297725319794350920797759) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G017082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P01AtanH3_exact : hsum (-q11EdgeS002G017082P01AtanDown ^ 2) 3 3 = q11EdgeS002G017082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G017082P01AtanDown = N3.frac (92998458497) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92998458497 : Int) * (92998458497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648713282818231499009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P01AtanDown ^ 2) = (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) := pow_two q11EdgeS002G017082P01AtanDown
  have hBridge8 : (q11EdgeS002G017082P01AtanDown ^ 2) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P01AtanDown ^ 2)) = N3.frac (-8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P01AtanH3 = N3.frac (143888289245829329912266922297725319794350920797759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9980c019a20d568a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P01AtanH4 = N3.frac (13220345596215556838276855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_165cd73ca9fa062e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8648713282818231499009 : Int) * (13220345596215556838276855 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-114338978561436998556839448740957021655200136695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P01AtanDown ^ 2)) * q11EdgeS002G017082P01AtanH4) = N3.frac (-114338978561436998556839448740957021655200136695) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-114338978561436998556839448740957021655200136695 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143888289245829329912266922297725319794350920797759 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082P01AtanDown ^ 2)) * q11EdgeS002G017082P01AtanH4)) = N3.frac (143888289245829329912266922297725319794350920797759) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143888289245829329912266922297725319794350920797759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143888289245829329912266922297725319794350920797759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082P01AtanDown ^ 2)) * q11EdgeS002G017082P01AtanH4)) = q11EdgeS002G017082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P01AtanDown ^ 2) 3 2 q11EdgeS002G017082P01AtanH4 q11EdgeS002G017082P01AtanH3 q11EdgeS002G017082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d2677ffd7852bfcf : q11EdgeS002G017082P01AtanH2 = N3.frac (174028967585601194472091568050462439425505123624772866887846465513185128659) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G017082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P01AtanH2_exact : hsum (-q11EdgeS002G017082P01AtanDown ^ 2) 2 4 = q11EdgeS002G017082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G017082P01AtanDown = N3.frac (92998458497) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92998458497 : Int) * (92998458497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648713282818231499009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P01AtanDown ^ 2) = (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) := pow_two q11EdgeS002G017082P01AtanDown
  have hBridge8 : (q11EdgeS002G017082P01AtanDown ^ 2) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P01AtanDown ^ 2)) = N3.frac (-8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P01AtanH2 = N3.frac (174028967585601194472091568050462439425505123624772866887846465513185128659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d2677ffd7852bfcf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P01AtanH3 = N3.frac (143888289245829329912266922297725319794350920797759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9980c019a20d568a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8648713282818231499009 : Int) * (143888289245829329912266922297725319794350920797759 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-177778365491770831330976904617298728283156433182681993238509682956845833 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P01AtanDown ^ 2)) * q11EdgeS002G017082P01AtanH3) = N3.frac (-177778365491770831330976904617298728283156433182681993238509682956845833) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-177778365491770831330976904617298728283156433182681993238509682956845833 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174028967585601194472091568050462439425505123624772866887846465513185128659 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082P01AtanDown ^ 2)) * q11EdgeS002G017082P01AtanH3)) = N3.frac (174028967585601194472091568050462439425505123624772866887846465513185128659) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174028967585601194472091568050462439425505123624772866887846465513185128659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174028967585601194472091568050462439425505123624772866887846465513185128659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082P01AtanDown ^ 2)) * q11EdgeS002G017082P01AtanH3)) = q11EdgeS002G017082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P01AtanDown ^ 2) 2 3 q11EdgeS002G017082P01AtanH3 q11EdgeS002G017082P01AtanH2 q11EdgeS002G017082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dae43b56181053b5 : q11EdgeS002G017082P01AtanH1 = N3.frac (350932734283397431089574183058180497155203320363028300045085221797484822551287022714673964248536109) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G017082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P01AtanH1_exact : hsum (-q11EdgeS002G017082P01AtanDown ^ 2) 1 5 = q11EdgeS002G017082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G017082P01AtanDown = N3.frac (92998458497) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92998458497 : Int) * (92998458497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648713282818231499009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P01AtanDown ^ 2) = (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) := pow_two q11EdgeS002G017082P01AtanDown
  have hBridge8 : (q11EdgeS002G017082P01AtanDown ^ 2) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P01AtanDown ^ 2)) = N3.frac (-8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P01AtanH1 = N3.frac (350932734283397431089574183058180497155203320363028300045085221797484822551287022714673964248536109) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dae43b56181053b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P01AtanH2 = N3.frac (174028967585601194472091568050462439425505123624772866887846465513185128659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d2677ffd7852bfcf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-8648713282818231499009 : Int) * (174028967585601194472091568050462439425505123624772866887846465513185128659 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1505126643552732505604398459795601754242925825819406996176643493181432202518668039114780095998931 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P01AtanDown ^ 2)) * q11EdgeS002G017082P01AtanH2) = N3.frac (-1505126643552732505604398459795601754242925825819406996176643493181432202518668039114780095998931) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1505126643552732505604398459795601754242925825819406996176643493181432202518668039114780095998931 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350932734283397431089574183058180497155203320363028300045085221797484822551287022714673964248536109 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082P01AtanDown ^ 2)) * q11EdgeS002G017082P01AtanH2)) = N3.frac (350932734283397431089574183058180497155203320363028300045085221797484822551287022714673964248536109) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350932734283397431089574183058180497155203320363028300045085221797484822551287022714673964248536109 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350932734283397431089574183058180497155203320363028300045085221797484822551287022714673964248536109 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082P01AtanDown ^ 2)) * q11EdgeS002G017082P01AtanH2)) = q11EdgeS002G017082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P01AtanDown ^ 2) 1 4 q11EdgeS002G017082P01AtanH2 q11EdgeS002G017082P01AtanH1 q11EdgeS002G017082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_76701a307ee6f736 : q11EdgeS002G017082P01AtanH0 = N3.frac (1275178573052647211548106878807289570684749595678184024057889757031030170896029152894345747514394282855539386213809075005139) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G017082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P01AtanH0_exact : hsum (-q11EdgeS002G017082P01AtanDown ^ 2) 0 6 = q11EdgeS002G017082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G017082P01AtanDown = N3.frac (92998458497) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92998458497 : Int) * (92998458497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648713282818231499009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P01AtanDown ^ 2) = (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) := pow_two q11EdgeS002G017082P01AtanDown
  have hBridge8 : (q11EdgeS002G017082P01AtanDown ^ 2) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P01AtanDown ^ 2)) = N3.frac (-8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P01AtanH0 = N3.frac (1275178573052647211548106878807289570684749595678184024057889757031030170896029152894345747514394282855539386213809075005139) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_76701a307ee6f736
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P01AtanH1 = N3.frac (350932734283397431089574183058180497155203320363028300045085221797484822551287022714673964248536109) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dae43b56181053b5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-8648713282818231499009 : Int) * (350932734283397431089574183058180497155203320363028300045085221797484822551287022714673964248536109 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-3035116600372540331573111334201307108454771772281614793286624456590402002307238447328702359273943705232683912700934215981 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P01AtanDown ^ 2)) * q11EdgeS002G017082P01AtanH1) = N3.frac (-3035116600372540331573111334201307108454771772281614793286624456590402002307238447328702359273943705232683912700934215981) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-3035116600372540331573111334201307108454771772281614793286624456590402002307238447328702359273943705232683912700934215981 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1275178573052647211548106878807289570684749595678184024057889757031030170896029152894345747514394282855539386213809075005139 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082P01AtanDown ^ 2)) * q11EdgeS002G017082P01AtanH1)) = N3.frac (1275178573052647211548106878807289570684749595678184024057889757031030170896029152894345747514394282855539386213809075005139) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1275178573052647211548106878807289570684749595678184024057889757031030170896029152894345747514394282855539386213809075005139 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1275178573052647211548106878807289570684749595678184024057889757031030170896029152894345747514394282855539386213809075005139 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082P01AtanDown ^ 2)) * q11EdgeS002G017082P01AtanH1)) = q11EdgeS002G017082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P01AtanDown ^ 2) 0 5 q11EdgeS002G017082P01AtanH1 q11EdgeS002G017082P01AtanH0 q11EdgeS002G017082P01AtanH1_exact hBridge33
theorem q11EdgeS002G017082P01AtanP0_exact : (q11EdgeS002G017082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G017082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G017082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_31a500e452cc8587 : q11EdgeS002G017082P01AtanP1 = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G017082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P01AtanP1_exact : (q11EdgeS002G017082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G017082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G017082P01AtanP1 = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_31a500e452cc8587
  have hBridge2 : q11EdgeS002G017082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082P01AtanDown = N3.frac (92998458497) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92998458497 : Int) * (92998458497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648713282818231499009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P01AtanDown ^ 2) = (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) := pow_two q11EdgeS002G017082P01AtanDown
  have hBridge10 : (q11EdgeS002G017082P01AtanDown ^ 2) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8648713282818231499009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648713282818231499009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P01AtanP0 * (q11EdgeS002G017082P01AtanDown ^ 2)) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8648713282818231499009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8648713282818231499009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P01AtanP0 * (q11EdgeS002G017082P01AtanDown ^ 2)) = q11EdgeS002G017082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P01AtanDown ^ 2) 0 q11EdgeS002G017082P01AtanP0 q11EdgeS002G017082P01AtanP1 q11EdgeS002G017082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_49c6f6310eb19c64 : q11EdgeS002G017082P01AtanP2 = N3.frac (74800241448396510791129319061046515167982081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G017082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P01AtanP2_exact : (q11EdgeS002G017082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G017082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G017082P01AtanP2 = N3.frac (74800241448396510791129319061046515167982081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_49c6f6310eb19c64
  have hBridge2 : q11EdgeS002G017082P01AtanP1 = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_31a500e452cc8587
  have hBridge3 : q11EdgeS002G017082P01AtanDown = N3.frac (92998458497) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92998458497 : Int) * (92998458497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648713282818231499009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P01AtanDown ^ 2) = (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) := pow_two q11EdgeS002G017082P01AtanDown
  have hBridge10 : (q11EdgeS002G017082P01AtanDown ^ 2) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8648713282818231499009 : Int) * (8648713282818231499009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (74800241448396510791129319061046515167982081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P01AtanP1 * (q11EdgeS002G017082P01AtanDown ^ 2)) = N3.frac (74800241448396510791129319061046515167982081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74800241448396510791129319061046515167982081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (74800241448396510791129319061046515167982081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P01AtanP1 * (q11EdgeS002G017082P01AtanDown ^ 2)) = q11EdgeS002G017082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P01AtanDown ^ 2) 1 q11EdgeS002G017082P01AtanP1 q11EdgeS002G017082P01AtanP2 q11EdgeS002G017082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f635103d4a7e2af3 : q11EdgeS002G017082P01AtanP3 = N3.frac (646925841772757734168253079886919751788430611568873475578281257729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G017082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P01AtanP3_exact : (q11EdgeS002G017082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G017082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G017082P01AtanP3 = N3.frac (646925841772757734168253079886919751788430611568873475578281257729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f635103d4a7e2af3
  have hBridge2 : q11EdgeS002G017082P01AtanP2 = N3.frac (74800241448396510791129319061046515167982081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_49c6f6310eb19c64
  have hBridge3 : q11EdgeS002G017082P01AtanDown = N3.frac (92998458497) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92998458497 : Int) * (92998458497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648713282818231499009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P01AtanDown ^ 2) = (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) := pow_two q11EdgeS002G017082P01AtanDown
  have hBridge10 : (q11EdgeS002G017082P01AtanDown ^ 2) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74800241448396510791129319061046515167982081 : Int) * (8648713282818231499009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (646925841772757734168253079886919751788430611568873475578281257729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P01AtanP2 * (q11EdgeS002G017082P01AtanDown ^ 2)) = N3.frac (646925841772757734168253079886919751788430611568873475578281257729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (646925841772757734168253079886919751788430611568873475578281257729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (646925841772757734168253079886919751788430611568873475578281257729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P01AtanP2 * (q11EdgeS002G017082P01AtanDown ^ 2)) = q11EdgeS002G017082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P01AtanDown ^ 2) 2 q11EdgeS002G017082P01AtanP2 q11EdgeS002G017082P01AtanP3 q11EdgeS002G017082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_71ef8dc7a2f8f190 : q11EdgeS002G017082P01AtanP4 = N3.frac (5595076120738415342530578345523697970735498460928636673938965705620344283213409537090561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G017082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P01AtanP4_exact : (q11EdgeS002G017082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G017082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G017082P01AtanP4 = N3.frac (5595076120738415342530578345523697970735498460928636673938965705620344283213409537090561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_71ef8dc7a2f8f190
  have hBridge2 : q11EdgeS002G017082P01AtanP3 = N3.frac (646925841772757734168253079886919751788430611568873475578281257729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f635103d4a7e2af3
  have hBridge3 : q11EdgeS002G017082P01AtanDown = N3.frac (92998458497) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92998458497 : Int) * (92998458497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648713282818231499009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P01AtanDown ^ 2) = (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) := pow_two q11EdgeS002G017082P01AtanDown
  have hBridge10 : (q11EdgeS002G017082P01AtanDown ^ 2) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (646925841772757734168253079886919751788430611568873475578281257729 : Int) * (8648713282818231499009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5595076120738415342530578345523697970735498460928636673938965705620344283213409537090561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P01AtanP3 * (q11EdgeS002G017082P01AtanDown ^ 2)) = N3.frac (5595076120738415342530578345523697970735498460928636673938965705620344283213409537090561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5595076120738415342530578345523697970735498460928636673938965705620344283213409537090561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5595076120738415342530578345523697970735498460928636673938965705620344283213409537090561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P01AtanP3 * (q11EdgeS002G017082P01AtanDown ^ 2)) = q11EdgeS002G017082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P01AtanDown ^ 2) 3 q11EdgeS002G017082P01AtanP3 q11EdgeS002G017082P01AtanP4 q11EdgeS002G017082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_37bd91800bd0b8b5 : q11EdgeS002G017082P01AtanP5 = N3.frac (48390209163809435941918046685762431196334123383651936375982686759432985525525362423040978278514628511614754049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G017082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P01AtanP5_exact : (q11EdgeS002G017082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G017082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G017082P01AtanP5 = N3.frac (48390209163809435941918046685762431196334123383651936375982686759432985525525362423040978278514628511614754049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_37bd91800bd0b8b5
  have hBridge2 : q11EdgeS002G017082P01AtanP4 = N3.frac (5595076120738415342530578345523697970735498460928636673938965705620344283213409537090561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_71ef8dc7a2f8f190
  have hBridge3 : q11EdgeS002G017082P01AtanDown = N3.frac (92998458497) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92998458497 : Int) * (92998458497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648713282818231499009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P01AtanDown ^ 2) = (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) := pow_two q11EdgeS002G017082P01AtanDown
  have hBridge10 : (q11EdgeS002G017082P01AtanDown ^ 2) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5595076120738415342530578345523697970735498460928636673938965705620344283213409537090561 : Int) * (8648713282818231499009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (48390209163809435941918046685762431196334123383651936375982686759432985525525362423040978278514628511614754049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P01AtanP4 * (q11EdgeS002G017082P01AtanDown ^ 2)) = N3.frac (48390209163809435941918046685762431196334123383651936375982686759432985525525362423040978278514628511614754049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48390209163809435941918046685762431196334123383651936375982686759432985525525362423040978278514628511614754049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (48390209163809435941918046685762431196334123383651936375982686759432985525525362423040978278514628511614754049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P01AtanP4 * (q11EdgeS002G017082P01AtanDown ^ 2)) = q11EdgeS002G017082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P01AtanDown ^ 2) 4 q11EdgeS002G017082P01AtanP4 q11EdgeS002G017082P01AtanP5 q11EdgeS002G017082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7a0c1c8000835980 : q11EdgeS002G017082P01AtanP6 = N3.frac (418513044753391175729257634130223984182666721073849978761803891883979409516127100333449028595315782896761247395742889590634122237441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G017082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P01AtanP6_exact : (q11EdgeS002G017082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G017082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G017082P01AtanP6 = N3.frac (418513044753391175729257634130223984182666721073849978761803891883979409516127100333449028595315782896761247395742889590634122237441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7a0c1c8000835980
  have hBridge2 : q11EdgeS002G017082P01AtanP5 = N3.frac (48390209163809435941918046685762431196334123383651936375982686759432985525525362423040978278514628511614754049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_37bd91800bd0b8b5
  have hBridge3 : q11EdgeS002G017082P01AtanDown = N3.frac (92998458497) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92998458497 : Int) * (92998458497 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648713282818231499009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P01AtanDown ^ 2) = (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanDown) := pow_two q11EdgeS002G017082P01AtanDown
  have hBridge10 : (q11EdgeS002G017082P01AtanDown ^ 2) = N3.frac (8648713282818231499009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48390209163809435941918046685762431196334123383651936375982686759432985525525362423040978278514628511614754049 : Int) * (8648713282818231499009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (418513044753391175729257634130223984182666721073849978761803891883979409516127100333449028595315782896761247395742889590634122237441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P01AtanP5 * (q11EdgeS002G017082P01AtanDown ^ 2)) = N3.frac (418513044753391175729257634130223984182666721073849978761803891883979409516127100333449028595315782896761247395742889590634122237441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (418513044753391175729257634130223984182666721073849978761803891883979409516127100333449028595315782896761247395742889590634122237441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (418513044753391175729257634130223984182666721073849978761803891883979409516127100333449028595315782896761247395742889590634122237441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P01AtanP5 * (q11EdgeS002G017082P01AtanDown ^ 2)) = q11EdgeS002G017082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P01AtanDown ^ 2) 5 q11EdgeS002G017082P01AtanP5 q11EdgeS002G017082P01AtanP6 q11EdgeS002G017082P01AtanP5_exact hBridge19
def q11EdgeS002G017082P01AtanSeries : QI := ⟨((1863759035734238852582593605577366318809520063000287910554075169353041744440402827279217553530350470551042482613590189435084967511088594760855324011847211014289 : Rat) / (6435 * 2 ^ 520)), ((1863759035754365836361219737425634399749037405423207602060495562526217084586773437499435282527687252166459273024637565915019853564428359150680986702594994612079 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G017082P01AtanShifted : QI := ⟨((1863759035734238852582593605577366318809520063000287910554075169353041744440402827279217553530350470551042482613590189435084967511088594760855324011847211014289 : Rat) / (6435 * 2 ^ 520)), ((1863759035754365836361219737425634399749037405423207602060495562526217084586773437499435282527687252166459273024637565915019853564428359150680986702594994612079 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G017082P01AtanPositive : QI := ⟨((626205131182919582459326655135417501519037267371729128726452210213925886041249855963464924742725263403646527654927894324814567902014710297397138162733667848907022290721749901 : Rat) / (122737884521484375 * 2 ^ 520)), ((626205131183303474211361101169002463691150469877377581578496171425401845169057550229209423090203110948391752962968294384192851220779400938676317977505190849721932887190357107 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G017082P01AtanValue : QI := ⟨((1634331192389 : Rat) / 1099511627776), ((1634331192391 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_06079579de835212 : q11EdgeS002G017082P01AtanSeries.lo = N3.frac (1863759035734238852582593605577366318809520063000287910554075169353041744440402827279217553530350470551042482613590189435084967511088594760855324011847211014289) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9d3f85e77fd4b685 : q11EdgeS002G017082P01AtanSeries.hi = N3.frac (1863759035754365836361219737425634399749037405423207602060495562526217084586773437499435282527687252166459273024637565915019853564428359150680986702594994612079) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P01AtanSeries_exact : atser q11EdgeS002G017082P01AtanRatio = q11EdgeS002G017082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G017082P01AtanRatio q11EdgeS002G017082P01AtanDown q11EdgeS002G017082P01AtanUp q11EdgeS002G017082P01AtanH0 q11EdgeS002G017082P01AtanP6 q11EdgeS002G017082P01AtanSeries
    q11EdgeS002G017082P01AtanDown_exact q11EdgeS002G017082P01AtanUp_exact q11EdgeS002G017082P01AtanH0_exact q11EdgeS002G017082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P01AtanDown = N3.frac (92998458497) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G017082P01AtanUp = N3.frac (46499229249) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G017082P01AtanH0 = N3.frac (1275178573052647211548106878807289570684749595678184024057889757031030170896029152894345747514394282855539386213809075005139) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_76701a307ee6f736
  have hBridge7 : q11EdgeS002G017082P01AtanP6 = N3.frac (418513044753391175729257634130223984182666721073849978761803891883979409516127100333449028595315782896761247395742889590634122237441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7a0c1c8000835980
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (92998458497 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92998458497 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G017082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (92998458497 : Int) * (1275178573052647211548106878807289570684749595678184024057889757031030170896029152894345747514394282855539386213809075005139 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (118589641602300294299139396687679928000386633144515127529676110094651673289229184477546880426185837624234958255353777230147379353216083 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanH0) = N3.frac (118589641602300294299139396687679928000386633144515127529676110094651673289229184477546880426185837624234958255353777230147379353216083) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (92998458497 : Int) * (418513044753391175729257634130223984182666721073849978761803891883979409516127100333449028595315782896761247395742889590634122237441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (38921068022951352856063399796280045886325715526569512521883950688225334255088112992537214346686441044333513301650944452077440736810681617986177 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanP6) = N3.frac (38921068022951352856063399796280045886325715526569512521883950688225334255088112992537214346686441044333513301650944452077440736810681617986177) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (38921068022951352856063399796280045886325715526569512521883950688225334255088112992537214346686441044333513301650944452077440736810681617986177 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (38921068022951352856063399796280045886325715526569512521883950688225334255088112992537214346686441044333513301650944452077440736810681617986177 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanP6) / (13 : Rat)) = N3.frac (38921068022951352856063399796280045886325715526569512521883950688225334255088112992537214346686441044333513301650944452077440736810681617986177) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((118589641602300294299139396687679928000386633144515127529676110094651673289229184477546880426185837624234958255353777230147379353216083 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (38921068022951352856063399796280045886325715526569512521883950688225334255088112992537214346686441044333513301650944452077440736810681617986177 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1863759035734238852582593605577366318809520063000287910554075169353041744440402827279217553530350470551042482613590189435084967511088594760855324011847211014289 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanH0) - ((q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanP6) / (13 : Rat))) = N3.frac (1863759035734238852582593605577366318809520063000287910554075169353041744440402827279217553530350470551042482613590189435084967511088594760855324011847211014289) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((118589641602300294299139396687679928000386633144515127529676110094651673289229184477546880426185837624234958255353777230147379353216083 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (38921068022951352856063399796280045886325715526569512521883950688225334255088112992537214346686441044333513301650944452077440736810681617986177 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1863759035734277384439936327416693821575318380245715373012446473170438409551584170360130090762213082393245702190224079613253601946096151427184766586649017329519 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanH0) + ((q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanP6) / (13 : Rat))) = N3.frac (1863759035734277384439936327416693821575318380245715373012446473170438409551584170360130090762213082393245702190224079613253601946096151427184766586649017329519) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((46499229249 : Int) * 1099511627776 - (92998458497 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G017082P01AtanUp - q11EdgeS002G017082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1863759035734277384439936327416693821575318380245715373012446473170438409551584170360130090762213082393245702190224079613253601946096151427184766586649017329519 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1863759035754365836361219737425634399749037405423207602060495562526217084586773437499435282527687252166459273024637565915019853564428359150680986702594994612079 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanH0) + ((q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G017082P01AtanUp - q11EdgeS002G017082P01AtanDown)) = N3.frac (1863759035754365836361219737425634399749037405423207602060495562526217084586773437499435282527687252166459273024637565915019853564428359150680986702594994612079) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G017082P01AtanSeries.lo = N3.frac (1863759035734238852582593605577366318809520063000287910554075169353041744440402827279217553530350470551042482613590189435084967511088594760855324011847211014289) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06079579de835212
  have hBridge52 : q11EdgeS002G017082P01AtanSeries.hi = N3.frac (1863759035754365836361219737425634399749037405423207602060495562526217084586773437499435282527687252166459273024637565915019853564428359150680986702594994612079) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d3f85e77fd4b685
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1863759035734238852582593605577366318809520063000287910554075169353041744440402827279217553530350470551042482613590189435084967511088594760855324011847211014289 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1863759035734238852582593605577366318809520063000287910554075169353041744440402827279217553530350470551042482613590189435084967511088594760855324011847211014289 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanH0) - ((q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanP6) / (13 : Rat))) = q11EdgeS002G017082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1863759035754365836361219737425634399749037405423207602060495562526217084586773437499435282527687252166459273024637565915019853564428359150680986702594994612079 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1863759035754365836361219737425634399749037405423207602060495562526217084586773437499435282527687252166459273024637565915019853564428359150680986702594994612079 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanH0) + ((q11EdgeS002G017082P01AtanDown * q11EdgeS002G017082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G017082P01AtanUp - q11EdgeS002G017082P01AtanDown)) = q11EdgeS002G017082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5c5c6102a4025362 : q11EdgeS002G017082P01AtanShifted.lo = N3.frac (1863759035734238852582593605577366318809520063000287910554075169353041744440402827279217553530350470551042482613590189435084967511088594760855324011847211014289) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_70a98918f80515b0 : q11EdgeS002G017082P01AtanShifted.hi = N3.frac (1863759035754365836361219737425634399749037405423207602060495562526217084586773437499435282527687252166459273024637565915019853564428359150680986702594994612079) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P01AtanShifted_exact : atanS q11EdgeS002G017082P01AtanReduced = q11EdgeS002G017082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G017082P01AtanReduced q11EdgeS002G017082P01AtanRatio q11EdgeS002G017082P01AtanIndex q11EdgeS002G017082P01AtanSeries q11EdgeS002G017082P01AtanShifted
    q11EdgeS002G017082P01AtanIndex_exact q11EdgeS002G017082P01AtanRatio_exact q11EdgeS002G017082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P01AtanSeries.lo = N3.frac (1863759035734238852582593605577366318809520063000287910554075169353041744440402827279217553530350470551042482613590189435084967511088594760855324011847211014289) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06079579de835212
  have hBridge5 : q11EdgeS002G017082P01AtanSeries.hi = N3.frac (1863759035754365836361219737425634399749037405423207602060495562526217084586773437499435282527687252166459273024637565915019853564428359150680986702594994612079) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d3f85e77fd4b685
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1863759035734238852582593605577366318809520063000287910554075169353041744440402827279217553530350470551042482613590189435084967511088594760855324011847211014289 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1863759035734238852582593605577366318809520063000287910554075169353041744440402827279217553530350470551042482613590189435084967511088594760855324011847211014289 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G017082P01AtanSeries.lo) = N3.frac (1863759035734238852582593605577366318809520063000287910554075169353041744440402827279217553530350470551042482613590189435084967511088594760855324011847211014289) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1863759035754365836361219737425634399749037405423207602060495562526217084586773437499435282527687252166459273024637565915019853564428359150680986702594994612079 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1863759035754365836361219737425634399749037405423207602060495562526217084586773437499435282527687252166459273024637565915019853564428359150680986702594994612079 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G017082P01AtanSeries.hi) = N3.frac (1863759035754365836361219737425634399749037405423207602060495562526217084586773437499435282527687252166459273024637565915019853564428359150680986702594994612079) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G017082P01AtanShifted.lo = N3.frac (1863759035734238852582593605577366318809520063000287910554075169353041744440402827279217553530350470551042482613590189435084967511088594760855324011847211014289) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c5c6102a4025362
  have hBridge17 : q11EdgeS002G017082P01AtanShifted.hi = N3.frac (1863759035754365836361219737425634399749037405423207602060495562526217084586773437499435282527687252166459273024637565915019853564428359150680986702594994612079) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70a98918f80515b0
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1863759035734238852582593605577366318809520063000287910554075169353041744440402827279217553530350470551042482613590189435084967511088594760855324011847211014289 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1863759035734238852582593605577366318809520063000287910554075169353041744440402827279217553530350470551042482613590189435084967511088594760855324011847211014289 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G017082P01AtanSeries.lo) = q11EdgeS002G017082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1863759035754365836361219737425634399749037405423207602060495562526217084586773437499435282527687252166459273024637565915019853564428359150680986702594994612079 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1863759035754365836361219737425634399749037405423207602060495562526217084586773437499435282527687252166459273024637565915019853564428359150680986702594994612079 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G017082P01AtanSeries.hi) = q11EdgeS002G017082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G017082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ebbafe414e750009 : q11EdgeS002G017082P01AtanPositive.lo = N3.frac (626205131182919582459326655135417501519037267371729128726452210213925886041249855963464924742725263403646527654927894324814567902014710297397138162733667848907022290721749901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f4d20c7f9f66eca : q11EdgeS002G017082P01AtanPositive.hi = N3.frac (626205131183303474211361101169002463691150469877377581578496171425401845169057550229209423090203110948391752962968294384192851220779400938676317977505190849721932887190357107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P01AtanPositive_exact : atanP q11EdgeS002G017082P01AtanMagnitude = q11EdgeS002G017082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G017082P01AtanMagnitude q11EdgeS002G017082P01AtanReduced q11EdgeS002G017082P01AtanShifted q11EdgeS002G017082P01AtanPositive
    q11EdgeS002G017082P01AtanReduced_exact q11EdgeS002G017082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P01AtanMagnitude = N3.frac (316945616972157767807) (26807769068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26807769068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26807769068749999999 rfl
  have hInt7 : (1 : Int) * 26807769068750000000 < (316945616972157767807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290137847903407767806 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G017082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G017082P01AtanShifted.lo = N3.frac (1863759035734238852582593605577366318809520063000287910554075169353041744440402827279217553530350470551042482613590189435084967511088594760855324011847211014289) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c5c6102a4025362
  have hBridge24 : q11EdgeS002G017082P01AtanShifted.hi = N3.frac (1863759035754365836361219737425634399749037405423207602060495562526217084586773437499435282527687252166459273024637565915019853564428359150680986702594994612079) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70a98918f80515b0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1863759035754365836361219737425634399749037405423207602060495562526217084586773437499435282527687252166459273024637565915019853564428359150680986702594994612079 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (626205131182919582459326655135417501519037267371729128726452210213925886041249855963464924742725263403646527654927894324814567902014710297397138162733667848907022290721749901 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082P01AtanShifted.hi) = N3.frac (626205131182919582459326655135417501519037267371729128726452210213925886041249855963464924742725263403646527654927894324814567902014710297397138162733667848907022290721749901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1863759035734238852582593605577366318809520063000287910554075169353041744440402827279217553530350470551042482613590189435084967511088594760855324011847211014289 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (626205131183303474211361101169002463691150469877377581578496171425401845169057550229209423090203110948391752962968294384192851220779400938676317977505190849721932887190357107 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082P01AtanShifted.lo) = N3.frac (626205131183303474211361101169002463691150469877377581578496171425401845169057550229209423090203110948391752962968294384192851220779400938676317977505190849721932887190357107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G017082P01AtanPositive.lo = N3.frac (626205131182919582459326655135417501519037267371729128726452210213925886041249855963464924742725263403646527654927894324814567902014710297397138162733667848907022290721749901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebbafe414e750009
  have hBridge46 : q11EdgeS002G017082P01AtanPositive.hi = N3.frac (626205131183303474211361101169002463691150469877377581578496171425401845169057550229209423090203110948391752962968294384192851220779400938676317977505190849721932887190357107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f4d20c7f9f66eca
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (626205131182919582459326655135417501519037267371729128726452210213925886041249855963464924742725263403646527654927894324814567902014710297397138162733667848907022290721749901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (626205131182919582459326655135417501519037267371729128726452210213925886041249855963464924742725263403646527654927894324814567902014710297397138162733667848907022290721749901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082P01AtanShifted.hi) = q11EdgeS002G017082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (626205131183303474211361101169002463691150469877377581578496171425401845169057550229209423090203110948391752962968294384192851220779400938676317977505190849721932887190357107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (626205131183303474211361101169002463691150469877377581578496171425401845169057550229209423090203110948391752962968294384192851220779400938676317977505190849721932887190357107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082P01AtanShifted.lo) = q11EdgeS002G017082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G017082P01AtanValue_exact : atanI q11EdgeS002G017082P01AtanArgument = q11EdgeS002G017082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G017082P01AtanArgument q11EdgeS002G017082P01AtanMagnitude q11EdgeS002G017082P01AtanPositive q11EdgeS002G017082P01AtanValue
    q11EdgeS002G017082P01AtanMagnitude_exact q11EdgeS002G017082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P01AtanArgument = N3.frac (316945616972157767807) (26807769068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26807769068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26807769068749999999 rfl
  have hInt7 : (0 : Int) * 26807769068750000000 ≤ (316945616972157767807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316945616972157767807 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G017082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082P01AtanPositive.lo = N3.frac (626205131182919582459326655135417501519037267371729128726452210213925886041249855963464924742725263403646527654927894324814567902014710297397138162733667848907022290721749901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebbafe414e750009
  have hBridge10 : q11EdgeS002G017082P01AtanPositive.hi = N3.frac (626205131183303474211361101169002463691150469877377581578496171425401845169057550229209423090203110948391752962968294384192851220779400938676317977505190849721932887190357107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f4d20c7f9f66eca
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1634331192389 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (626205131182919582459326655135417501519037267371729128726452210213925886041249855963464924742725263403646527654927894324814567902014710297397138162733667848907022290721749901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 59575007501888980778896906638359657433615578180832639570799409313012437045339360653472815353090824450137429460072002627540546208990597315615008613969224548587535535676850176 rfl
  have hInt13 : (626205131182919582459326655135417501519037267371729128726452210213925886041249855963464924742725263403646527654927894324814567902014710297397138162733667848907022290721749901 : Int) * 1099511627776 < ((1634331192389 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 361710363734344477891800607343352353456666253144909798835700189760959982551942254560004045529253040575181686787144978511345714708464852770348372886783466651412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G017082P01AtanPositive.lo) = N3.frac (1634331192389) 1099511627776 := root129_rdn_cert (1634331192389 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1634331192391 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (626205131183303474211361101169002463691150469877377581578496171425401845169057550229209423090203110948391752962968294384192851220779400938676317977505190849721932887190357107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 60383081434829840117627915312219607269185976621935681505236602345723165874132239991906172494334633072189603270118367848126777797479444227291051269843057763696921888300204031 rfl
  have hInt17 : (626205131183303474211361101169002463691150469877377581578496171425401845169057550229209423090203110948391752962968294384192851220779400938676317977505190849721932887190357107 : Int) * 1099511627776 ≤ (1634331192391 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 360902289801403618553069598669492403621095854703806756901262996728249253723149375221570688388009231953129512977098613290759483119976005858672330230909633436303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G017082P01AtanPositive.hi) = N3.frac (1634331192391) 1099511627776 := root129_rup_cert (1634331192391 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G017082P01AtanValue.lo = N3.frac (1634331192389) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G017082P01AtanValue.hi = N3.frac (1634331192391) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1634331192389 : Int) * 1099511627776 = (1634331192389 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G017082P01AtanPositive.lo) = q11EdgeS002G017082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1634331192391 : Int) * 1099511627776 = (1634331192391 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G017082P01AtanPositive.hi) = q11EdgeS002G017082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G017082P01 : EV := ⟨⟨((-23431229639 : Rat) / 68719476736), ((-374899674221 : Rat) / 1099511627776)⟩, ⟨((775419253283 : Rat) / 1099511627776), ((193854813321 : Rat) / 274877906944)⟩, ⟨((1634331192389 : Rat) / 1099511627776), ((1634331192391 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G017082P01AtU_exact : edge q11EdgeS002G017082P01U q11EdgeS002G017082Y = q11EdgeS002G017082P01 := by
  refine q11Edge082_exact q11EdgeS002G017082P01U q11EdgeS002G017082Y q11EdgeS002G017082P01LogArgument q11EdgeS002G017082P01AtanArgument q11EdgeS002G017082P01LogValue q11EdgeS002G017082P01AtanValue q11EdgeS002G017082P01
    q11EdgeS002G017082P01LogArgument_exact q11EdgeS002G017082P01AtanArgument_exact q11EdgeS002G017082P01LogValue_exact q11EdgeS002G017082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P01U = N3.frac (316945616972157767807) (157127062124604402500) := rfl
  have hBridge5 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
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
  have hInt17 : 0 < (157127062124604402500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157127062124604402499 rfl
  have hInt18 : (0 : Int) * 157127062124604402500 ≤ (316945616972157767807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316945616972157767807 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G017082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62850824849841761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62850824849841760 rfl
  have hInt22 : (0 : Int) * 62850824849841761 ≤ (10723107627500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10723107627500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G017082P01LogValue.lo = N3.frac (775419253283) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G017082P01LogValue.hi = N3.frac (193854813321) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (775419253283 : Int) * (1099511627776 : Int) = (775419253283 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P01LogValue.lo) = N3.frac (775419253283) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (193854813321 : Int) * (274877906944 : Int) = (193854813321 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P01LogValue.hi) = N3.frac (193854813321) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G017082P01AtanValue.lo = N3.frac (1634331192389) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G017082P01AtanValue.hi = N3.frac (1634331192391) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((775419253283 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-324092374493 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P01LogValue.lo) - (1 : Rat)) = N3.frac (-324092374493) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (157127062124604402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172763031844284463532830883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (316945616972157767807 : Int) * (-324092374493 : Int) * (172763031844284463532830883840000 : Int) = (-102719657589655492038385183346851 : Int) * 157127062124604402500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P01LogValue.lo) - (1 : Rat))) = N3.frac (-102719657589655492038385183346851) (172763031844284463532830883840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10723107627500000 : Int) * (1634331192389 : Int) * (2159537898053555794160386048 : Int) = (547659664842739245221796875 : Int) * 62850824849841761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G017082Y * q11EdgeS002G017082P01AtanValue.lo) = N3.frac (547659664842739245221796875) (2159537898053555794160386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172763031844284463532830883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172763031844284463532830883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-102719657589655492038385183346851 : Int) * 2159537898053555794160386048 + (547659664842739245221796875 : Int) * 172763031844284463532830883840000) * (172763031844284463532830883840000 : Int) = (-58906884402236352420641433346851 : Int) * 172763031844284463532830883840000 * 2159537898053555794160386048 := rfl
  have hBridge57 : ((q11EdgeS002G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P01AtanValue.lo)) = N3.frac (-58906884402236352420641433346851) (172763031844284463532830883840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((193854813321 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-81023093623 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P01LogValue.hi) - (1 : Rat)) = N3.frac (-81023093623) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (157127062124604402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43190757961071115883207720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (316945616972157767807 : Int) * (-81023093623 : Int) * (43190757961071115883207720960000 : Int) = (-25679914397334636605353256394761 : Int) * 157127062124604402500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P01LogValue.hi) - (1 : Rat))) = N3.frac (-25679914397334636605353256394761) (43190757961071115883207720960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10723107627500000 : Int) * (1634331192391 : Int) * (2159537898053555794160386048 : Int) = (547659664843409439448515625 : Int) * 62850824849841761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G017082Y * q11EdgeS002G017082P01AtanValue.hi) = N3.frac (547659664843409439448515625) (2159537898053555794160386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43190757961071115883207720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2159537898053555794160386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43190757961071115883207720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-25679914397334636605353256394761 : Int) * 2159537898053555794160386048 + (547659664843409439448515625 : Int) * 43190757961071115883207720960000) * (43190757961071115883207720960000 : Int) = (-14726721100466447816382943894761 : Int) * 43190757961071115883207720960000 * 2159537898053555794160386048 := rfl
  have hBridge77 : ((q11EdgeS002G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P01AtanValue.hi)) = N3.frac (-14726721100466447816382943894761) (43190757961071115883207720960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172763031844284463532830883840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-374899674224 : Int) * 172763031844284463532830883840000 ≤ (-58906884402236352420641433346851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57226690142646238876035526426624 rfl
  have hInt80 : (-58906884402236352420641433346851 : Int) * 1099511627776 < ((-374899674224 : Int)+1) * 172763031844284463532830883840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115536341701638224656795357413375 rfl
  have hBridge81 : (rdn ((q11EdgeS002G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P01AtanValue.lo))) = N3.frac (-374899674224) 1099511627776 := root129_rdn_cert (-374899674224 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43190757961071115883207720960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-374899674221 : Int)-1) * 43190757961071115883207720960000 < (-14726721100466447816382943894761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29784231324812985967532744638463 rfl
  have hInt84 : (-14726721100466447816382943894761 : Int) * 1099511627776 ≤ (-374899674221 : Int) * 43190757961071115883207720960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13406526636258129915674976321536 rfl
  have hBridge85 : (rup ((q11EdgeS002G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P01AtanValue.hi))) = N3.frac (-374899674221) 1099511627776 := root129_rup_cert (-374899674221 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G017082P01.g.lo = N3.frac (-23431229639) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-374899674224 : Int) * 68719476736 = (-23431229639 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P01AtanValue.lo))) = q11EdgeS002G017082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G017082P01.g.hi = N3.frac (-374899674221) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-374899674221 : Int) * 1099511627776 = (-374899674221 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P01AtanValue.hi))) = q11EdgeS002G017082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G017082P01.l.lo = N3.frac (775419253283) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (775419253283 : Int) * 1099511627776 = (775419253283 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P01LogValue.lo) = q11EdgeS002G017082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G017082P01.l.hi = N3.frac (193854813321) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (193854813321 : Int) * 274877906944 = (193854813321 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P01LogValue.hi) = q11EdgeS002G017082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G017082P01.a.lo = N3.frac (1634331192389) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1634331192389 : Int) * 1099511627776 = (1634331192389 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G017082P01AtanValue.lo = q11EdgeS002G017082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G017082P01.a.hi = N3.frac (1634331192391) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1634331192391 : Int) * 1099511627776 = (1634331192391 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G017082P01AtanValue.hi = q11EdgeS002G017082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G017082P01_exact : edge (q11EdgeS002G017082X - pinnedEdge 1) q11EdgeS002G017082Y = q11EdgeS002G017082P01 := by
  rw [q11EdgeS002G017082P01U_exact]
  exact q11EdgeS002G017082P01AtU_exact

end Li2Lean.P0.Q11Data
end
