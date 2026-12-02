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
def q11EdgeS002G017082F01U : Rat := ((1223117716911582044989 : Rat) / 314254124249208805000)
def q11EdgeS002G017082F01LogArgument : Rat := ((1498891575352774671426997924994327220010121 : Rat) / 98755654607637165478828668489528025000000)
def q11EdgeS002G017082F01AtanArgument : Rat := ((1223117716911582044989 : Rat) / 53615538137500000000)
theorem q11EdgeS002G017082F01U_exact : q11EdgeS002G017082X + frequencyEdge 1 = q11EdgeS002G017082F01U := by
  have hBridge1 : q11EdgeS002G017082X = N3.frac (751736530537768837489) (314254124249208805000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751736530537768837489 : Int) * 2 + (3 : Int) * 314254124249208805000) * (314254124249208805000 : Int) = (1223117716911582044989 : Int) * 314254124249208805000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G017082X + frequencyEdge 1) = N3.frac (1223117716911582044989) (314254124249208805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G017082F01U = N3.frac (1223117716911582044989) (314254124249208805000) := rfl
  have hInt9 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1223117716911582044989 : Int) * 314254124249208805000 = (1223117716911582044989 : Int) * 314254124249208805000 := rfl
  have hBridge12 : (q11EdgeS002G017082X + frequencyEdge 1) = q11EdgeS002G017082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G017082F01LogArgument_exact : q11EdgeS002G017082F01U ^ 2 + q11EdgeS002G017082Y ^ 2 = q11EdgeS002G017082F01LogArgument := by
  have hBridge1 : q11EdgeS002G017082F01U = N3.frac (1223117716911582044989) (314254124249208805000) := rfl
  have hInt2 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1223117716911582044989 : Int) * (1223117716911582044989 : Int) * (98755654607637165478828668489528025000000 : Int) = (1496016949423000954458091674994327220010121 : Int) * 314254124249208805000 * 314254124249208805000 := rfl
  have hBridge6 : (q11EdgeS002G017082F01U * q11EdgeS002G017082F01U) = N3.frac (1496016949423000954458091674994327220010121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F01U ^ 2) = (q11EdgeS002G017082F01U * q11EdgeS002G017082F01U) := pow_two q11EdgeS002G017082F01U
  have hBridge8 : (q11EdgeS002G017082F01U ^ 2) = N3.frac (1496016949423000954458091674994327220010121) (98755654607637165478828668489528025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
  have hInt10 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3950226184305486619153146739581121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10723107627500000 : Int) * (10723107627500000 : Int) * (3950226184305486619153146739581121 : Int) = (114985037190948678756250000000000 : Int) * 62850824849841761 * 62850824849841761 := rfl
  have hBridge14 : (q11EdgeS002G017082Y * q11EdgeS002G017082Y) = N3.frac (114985037190948678756250000000000) (3950226184305486619153146739581121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G017082Y ^ 2) = (q11EdgeS002G017082Y * q11EdgeS002G017082Y) := pow_two q11EdgeS002G017082Y
  have hBridge16 : (q11EdgeS002G017082Y ^ 2) = N3.frac (114985037190948678756250000000000) (3950226184305486619153146739581121) := hBridge15.trans hBridge14
  have hInt17 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3950226184305486619153146739581121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1496016949423000954458091674994327220010121 : Int) * 3950226184305486619153146739581121 + (114985037190948678756250000000000 : Int) * 98755654607637165478828668489528025000000) * (98755654607637165478828668489528025000000 : Int) = (1498891575352774671426997924994327220010121 : Int) * 98755654607637165478828668489528025000000 * 3950226184305486619153146739581121 := rfl
  have hBridge21 : ((q11EdgeS002G017082F01U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = N3.frac (1498891575352774671426997924994327220010121) (98755654607637165478828668489528025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G017082F01LogArgument = N3.frac (1498891575352774671426997924994327220010121) (98755654607637165478828668489528025000000) := rfl
  have hInt23 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1498891575352774671426997924994327220010121 : Int) * 98755654607637165478828668489528025000000 = (1498891575352774671426997924994327220010121 : Int) * 98755654607637165478828668489528025000000 := rfl
  have hBridge26 : ((q11EdgeS002G017082F01U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = q11EdgeS002G017082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G017082F01AtanArgument_exact : q11EdgeS002G017082F01U / q11EdgeS002G017082Y = q11EdgeS002G017082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G017082F01U = N3.frac (1223117716911582044989) (314254124249208805000) := rfl
  have hBridge2 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10723107627500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1223117716911582044989 : Int) * 62850824849841761 * (53615538137500000000 : Int) = (1223117716911582044989 : Int) * 314254124249208805000 * (10723107627500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G017082F01U / q11EdgeS002G017082Y) = N3.frac (1223117716911582044989) (53615538137500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G017082F01AtanArgument = N3.frac (1223117716911582044989) (53615538137500000000) := rfl
  have hInt10 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1223117716911582044989 : Int) * 53615538137500000000 = (1223117716911582044989 : Int) * 53615538137500000000 := rfl
  have hBridge13 : (q11EdgeS002G017082F01U / q11EdgeS002G017082Y) = q11EdgeS002G017082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G017082F01LogK : Int := 4
def q11EdgeS002G017082F01LogDown : Rat := ((1043009082887 : Rat) / 1099511627776)
def q11EdgeS002G017082F01LogUp : Rat := ((130376135361 : Rat) / 137438953472)
def q11EdgeS002G017082F01LogY : Rat := ((-56502544889 : Rat) / 2142520710663)
theorem q11EdgeS002G017082F01LogK_exact : logRed q11EdgeS002G017082F01LogArgument = q11EdgeS002G017082F01LogK := by
  have hBridge1 : q11EdgeS002G017082F01LogArgument = N3.frac (1498891575352774671426997924994327220010121) (98755654607637165478828668489528025000000) := rfl
  have hInt2 : (98755654607637165478828668489528025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-48662480873048679621479416875258503163719 : Int) * 1498891575352774671426997924994327220010121 + (738588417100497647738536438486095617264708 : Int) * 98755654607637165478828668489528025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G017082F01LogArgument.num = (1498891575352774671426997924994327220010121 : Int) ∧ q11EdgeS002G017082F01LogArgument.den = (98755654607637165478828668489528025000000 : Nat) := N3.canonical hInt2 (-48662480873048679621479416875258503163719) (738588417100497647738536438486095617264708) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1498891575352774671426997924994327220010121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1498891575352774671426997924994327220010121 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1498891575352774671426997924994327220010121 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98755654607637165478828668489528025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98755654607637165478828668489528025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98755654607637165478828668489528025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1580090473722194647661258695832448400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1498891575352774671426997924994327220010121 : Int) * 1 * (1580090473722194647661258695832448400000000 : Int) = (1498891575352774671426997924994327220010121 : Int) * 98755654607637165478828668489528025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G017082F01LogArgument / pow2z (4 : Int)) = N3.frac (1498891575352774671426997924994327220010121) (1580090473722194647661258695832448400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1580090473722194647661258695832448400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580090473722194647661258695832448399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1498891575352774671426997924994327220010121 : Int) * 3 ≤ (4 : Int) * 1580090473722194647661258695832448400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1823687168830454576364041008346811939969637 rfl
  have hBridge42 : (q11EdgeS002G017082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1580090473722194647661258695832448400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580090473722194647661258695832448399999999 rfl
  have hInt45 : (2 : Int) * 1580090473722194647661258695832448400000000 ≤ (1498891575352774671426997924994327220010121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1336493778613934718958476383318084860030363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G017082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G017082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G017082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1498891575352774671426997924994327220010121 : Int) - (Nat.log2 98755654607637165478828668489528025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G017082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G017082F01LogDown_exact : rdn (q11EdgeS002G017082F01LogArgument / pow2z q11EdgeS002G017082F01LogK) = q11EdgeS002G017082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G017082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G017082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F01LogArgument = N3.frac (1498891575352774671426997924994327220010121) (98755654607637165478828668489528025000000) := rfl
  have hInt10 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1580090473722194647661258695832448400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1498891575352774671426997924994327220010121 : Int) * 1 * (1580090473722194647661258695832448400000000 : Int) = (1498891575352774671426997924994327220010121 : Int) * 98755654607637165478828668489528025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F01LogArgument / pow2z q11EdgeS002G017082F01LogK) = N3.frac (1498891575352774671426997924994327220010121) (1580090473722194647661258695832448400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1580090473722194647661258695832448400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1043009082887 : Int) * 1580090473722194647661258695832448400000000 ≤ (1498891575352774671426997924994327220010121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 390627744772513483231382539562489104720896 rfl
  have hInt18 : (1498891575352774671426997924994327220010121 : Int) * 1099511627776 < ((1043009082887 : Int)+1) * 1580090473722194647661258695832448400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1189462728949681164429876156269959295279103 rfl
  have hBridge19 : (rdn (q11EdgeS002G017082F01LogArgument / pow2z q11EdgeS002G017082F01LogK)) = N3.frac (1043009082887) 1099511627776 := root129_rdn_cert (1043009082887 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082F01LogDown = N3.frac (1043009082887) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1043009082887 : Int) * 1099511627776 = (1043009082887 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G017082F01LogArgument / pow2z q11EdgeS002G017082F01LogK)) = q11EdgeS002G017082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082F01LogUp_exact : rup (q11EdgeS002G017082F01LogArgument / pow2z q11EdgeS002G017082F01LogK) = q11EdgeS002G017082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G017082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G017082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F01LogArgument = N3.frac (1498891575352774671426997924994327220010121) (98755654607637165478828668489528025000000) := rfl
  have hInt10 : (98755654607637165478828668489528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1580090473722194647661258695832448400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1498891575352774671426997924994327220010121 : Int) * 1 * (1580090473722194647661258695832448400000000 : Int) = (1498891575352774671426997924994327220010121 : Int) * 98755654607637165478828668489528025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F01LogArgument / pow2z q11EdgeS002G017082F01LogK) = N3.frac (1498891575352774671426997924994327220010121) (1580090473722194647661258695832448400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1580090473722194647661258695832448400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1043009082888 : Int)-1) * 1580090473722194647661258695832448400000000 < (1498891575352774671426997924994327220010121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390627744772513483231382539562489104720895 rfl
  have hInt18 : (1498891575352774671426997924994327220010121 : Int) * 1099511627776 ≤ (1043009082888 : Int) * 1580090473722194647661258695832448400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1189462728949681164429876156269959295279104 rfl
  have hBridge19 : (rup (q11EdgeS002G017082F01LogArgument / pow2z q11EdgeS002G017082F01LogK)) = N3.frac (1043009082888) 1099511627776 := root129_rup_cert (1043009082888 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082F01LogUp = N3.frac (130376135361) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1043009082888 : Int) * 137438953472 = (130376135361 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G017082F01LogArgument / pow2z q11EdgeS002G017082F01LogK)) = q11EdgeS002G017082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082F01LogY_exact : logCoordinate q11EdgeS002G017082F01LogDown = q11EdgeS002G017082F01LogY := by
  have hBridge1 : q11EdgeS002G017082F01LogDown = N3.frac (1043009082887) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1043009082887 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-56502544889 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G017082F01LogDown - (1 : Rat)) = N3.frac (-56502544889) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1043009082887 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2142520710663 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G017082F01LogDown + (1 : Rat)) = N3.frac (2142520710663) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-56502544889 : Int) * 1099511627776 * (2142520710663 : Int) = (-56502544889 : Int) * 1099511627776 * (2142520710663 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G017082F01LogDown - (1 : Rat)) / (q11EdgeS002G017082F01LogDown + (1 : Rat))) = N3.frac (-56502544889) (2142520710663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G017082F01LogDown = ((q11EdgeS002G017082F01LogDown - (1 : Rat)) / (q11EdgeS002G017082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G017082F01LogDown = N3.frac (-56502544889) (2142520710663) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G017082F01LogY = N3.frac (-56502544889) (2142520710663) := rfl
  have hInt23 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-56502544889 : Int) * 2142520710663 = (-56502544889 : Int) * 2142520710663 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G017082F01LogDown = q11EdgeS002G017082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G017082F01LogH0 : Rat := ((12458655552848843262760753043675941985410451980874950413894940057965405938219955644963716303105285937130670659536740313839796 : Rat) / 12455766759657986935231035689648964134892625552623350976250101892489232482458008256520023949375815412155656495073134194731855)
def q11EdgeS002G017082F01LogH1 : Rat := ((904858006971806661795263544064929816795253176418662087269425090961288527266264365857830907388175221 : Rat) / 2713441168253095225964508649900189763631784555201698361156549150841501092580414014042656517383911295)
def q11EdgeS002G017082F01LogH2 : Rat := ((118281318472186910072487337481632884390770082865107948267685092987432299936 : Rat) / 591112784595276937432017637468528021458704840742708532466695323665341115055)
def q11EdgeS002G017082F01LogH3 : Rat := ((25768271273290544002296661080269378340112548963295 : Rat) / 180280324290836841591240556820069368953701162633733)
def q11EdgeS002G017082F01LogH4 : Rat := ((623741701111471028655508 : Rat) / 5610482772424305797877251)
def q11EdgeS002G017082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082F01LogP1 : Rat := ((3192537578933460022321 : Rat) / 4590394995619886561899569)
def q11EdgeS002G017082F01LogP2 : Rat := ((10192296192902318482512370170347521818227041 : Rat) / 21071726215812098367807337810137978189393642385761)
def q11EdgeS002G017082F01LogP3 : Rat := ((32539288611461089670473519151139372631235926017015946196505782161 : Rat) / 96727546570136226125239249767577312602333519394261396221822871145237637009)
def q11EdgeS002G017082F01LogP4 : Rat := ((103882901683851095331378276804138302362027410141886699659231691605677768526212623615681 : Rat) / 444017645714142855157828688165485597685201109033005186371071679228609269694976838661525611935549121)
def q11EdgeS002G017082F01LogP5 : Rat := ((331650067434344633326463403163365941357184123412020753774356350500592872119066037049843729474503557985615601 : Rat) / 2038216378853125134855987658306194131164247817702002887022743946043692588038583169248731191716042521989107426466512868228849)
def q11EdgeS002G017082F01LogP6 : Rat := ((1058805303339961369047390053067736929545019827886634102214409693234007779454758335477163246889238942468611766493201034706385829921 : Rat) / 9356218265477872402646278926127590061397872432079579708309094998656489816023665949949619126381064209170177331855614542935909386278436881958046466081)
theorem q11EdgeS002G017082F01LogH6_exact : hsum (q11EdgeS002G017082F01LogY ^ 2) 6 0 = q11EdgeS002G017082F01LogH6 := by
  have hBridge1 : q11EdgeS002G017082F01LogY = N3.frac (-56502544889) (2142520710663) := rfl
  have hInt2 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56502544889 : Int) * (-56502544889 : Int) * (4590394995619886561899569 : Int) = (3192537578933460022321 : Int) * 2142520710663 * 2142520710663 := rfl
  have hBridge6 : (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) = N3.frac (3192537578933460022321) (4590394995619886561899569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F01LogY ^ 2) = (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) := pow_two q11EdgeS002G017082F01LogY
  have hBridge8 : (q11EdgeS002G017082F01LogY ^ 2) = N3.frac (3192537578933460022321) (4590394995619886561899569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G017082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G017082F01LogH5_exact : hsum (q11EdgeS002G017082F01LogY ^ 2) 5 1 = q11EdgeS002G017082F01LogH5 := by
  have hBridge1 : q11EdgeS002G017082F01LogY = N3.frac (-56502544889) (2142520710663) := rfl
  have hInt2 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56502544889 : Int) * (-56502544889 : Int) * (4590394995619886561899569 : Int) = (3192537578933460022321 : Int) * 2142520710663 * 2142520710663 := rfl
  have hBridge6 : (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) = N3.frac (3192537578933460022321) (4590394995619886561899569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F01LogY ^ 2) = (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) := pow_two q11EdgeS002G017082F01LogY
  have hBridge8 : (q11EdgeS002G017082F01LogY ^ 2) = N3.frac (3192537578933460022321) (4590394995619886561899569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3192537578933460022321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4590394995619886561899569 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G017082F01LogY ^ 2) * q11EdgeS002G017082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082F01LogY ^ 2) * q11EdgeS002G017082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082F01LogY ^ 2) * q11EdgeS002G017082F01LogH6)) = q11EdgeS002G017082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F01LogY ^ 2) 5 0 q11EdgeS002G017082F01LogH6 q11EdgeS002G017082F01LogH5 q11EdgeS002G017082F01LogH6_exact hBridge32
theorem q11EdgeS002G017082F01LogH4_exact : hsum (q11EdgeS002G017082F01LogY ^ 2) 4 2 = q11EdgeS002G017082F01LogH4 := by
  have hBridge1 : q11EdgeS002G017082F01LogY = N3.frac (-56502544889) (2142520710663) := rfl
  have hInt2 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56502544889 : Int) * (-56502544889 : Int) * (4590394995619886561899569 : Int) = (3192537578933460022321 : Int) * 2142520710663 * 2142520710663 := rfl
  have hBridge6 : (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) = N3.frac (3192537578933460022321) (4590394995619886561899569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F01LogY ^ 2) = (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) := pow_two q11EdgeS002G017082F01LogY
  have hBridge8 : (q11EdgeS002G017082F01LogY ^ 2) = N3.frac (3192537578933460022321) (4590394995619886561899569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F01LogH4 = N3.frac (623741701111471028655508) (5610482772424305797877251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50494344951818752180895259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3192537578933460022321 : Int) * (1 : Int) * (50494344951818752180895259 : Int) = (3192537578933460022321 : Int) * 4590394995619886561899569 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G017082F01LogY ^ 2) * q11EdgeS002G017082F01LogH5) = N3.frac (3192537578933460022321) (50494344951818752180895259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50494344951818752180895259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5610482772424305797877251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50494344951818752180895259 + (3192537578933460022321 : Int) * 9) * (5610482772424305797877251 : Int) = (623741701111471028655508 : Int) * 9 * 50494344951818752180895259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082F01LogY ^ 2) * q11EdgeS002G017082F01LogH5)) = N3.frac (623741701111471028655508) (5610482772424305797877251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5610482772424305797877251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5610482772424305797877251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (623741701111471028655508 : Int) * 5610482772424305797877251 = (623741701111471028655508 : Int) * 5610482772424305797877251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082F01LogY ^ 2) * q11EdgeS002G017082F01LogH5)) = q11EdgeS002G017082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F01LogY ^ 2) 4 1 q11EdgeS002G017082F01LogH5 q11EdgeS002G017082F01LogH4 q11EdgeS002G017082F01LogH5_exact hBridge32
theorem q11EdgeS002G017082F01LogH3_exact : hsum (q11EdgeS002G017082F01LogY ^ 2) 3 3 = q11EdgeS002G017082F01LogH3 := by
  have hBridge1 : q11EdgeS002G017082F01LogY = N3.frac (-56502544889) (2142520710663) := rfl
  have hInt2 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56502544889 : Int) * (-56502544889 : Int) * (4590394995619886561899569 : Int) = (3192537578933460022321 : Int) * 2142520710663 * 2142520710663 := rfl
  have hBridge6 : (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) = N3.frac (3192537578933460022321) (4590394995619886561899569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F01LogY ^ 2) = (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) := pow_two q11EdgeS002G017082F01LogY
  have hBridge8 : (q11EdgeS002G017082F01LogY ^ 2) = N3.frac (3192537578933460022321) (4590394995619886561899569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F01LogH3 = N3.frac (25768271273290544002296661080269378340112548963295) (180280324290836841591240556820069368953701162633733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F01LogH4 = N3.frac (623741701111471028655508) (5610482772424305797877251) := rfl
  have hInt19 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5610482772424305797877251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25754332041548120227320079545724195564814451804819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3192537578933460022321 : Int) * (623741701111471028655508 : Int) * (25754332041548120227320079545724195564814451804819 : Int) = (1991318820346253568083076363597539328299594068 : Int) * 4590394995619886561899569 * 5610482772424305797877251 := rfl
  have hBridge23 : ((q11EdgeS002G017082F01LogY ^ 2) * q11EdgeS002G017082F01LogH4) = N3.frac (1991318820346253568083076363597539328299594068) (25754332041548120227320079545724195564814451804819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25754332041548120227320079545724195564814451804819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (180280324290836841591240556820069368953701162633733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25754332041548120227320079545724195564814451804819 + (1991318820346253568083076363597539328299594068 : Int) * 7) * (180280324290836841591240556820069368953701162633733 : Int) = (25768271273290544002296661080269378340112548963295 : Int) * 7 * 25754332041548120227320079545724195564814451804819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082F01LogY ^ 2) * q11EdgeS002G017082F01LogH4)) = N3.frac (25768271273290544002296661080269378340112548963295) (180280324290836841591240556820069368953701162633733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (180280324290836841591240556820069368953701162633733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (180280324290836841591240556820069368953701162633733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25768271273290544002296661080269378340112548963295 : Int) * 180280324290836841591240556820069368953701162633733 = (25768271273290544002296661080269378340112548963295 : Int) * 180280324290836841591240556820069368953701162633733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082F01LogY ^ 2) * q11EdgeS002G017082F01LogH4)) = q11EdgeS002G017082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F01LogY ^ 2) 3 2 q11EdgeS002G017082F01LogH4 q11EdgeS002G017082F01LogH3 q11EdgeS002G017082F01LogH4_exact hBridge32
theorem q11EdgeS002G017082F01LogH2_exact : hsum (q11EdgeS002G017082F01LogY ^ 2) 2 4 = q11EdgeS002G017082F01LogH2 := by
  have hBridge1 : q11EdgeS002G017082F01LogY = N3.frac (-56502544889) (2142520710663) := rfl
  have hInt2 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56502544889 : Int) * (-56502544889 : Int) * (4590394995619886561899569 : Int) = (3192537578933460022321 : Int) * 2142520710663 * 2142520710663 := rfl
  have hBridge6 : (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) = N3.frac (3192537578933460022321) (4590394995619886561899569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F01LogY ^ 2) = (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) := pow_two q11EdgeS002G017082F01LogY
  have hBridge8 : (q11EdgeS002G017082F01LogY ^ 2) = N3.frac (3192537578933460022321) (4590394995619886561899569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F01LogH2 = N3.frac (118281318472186910072487337481632884390770082865107948267685092987432299936) (591112784595276937432017637468528021458704840742708532466695323665341115055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F01LogH3 = N3.frac (25768271273290544002296661080269378340112548963295) (180280324290836841591240556820069368953701162633733) := rfl
  have hInt19 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (180280324290836841591240556820069368953701162633733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118222556919055387486403527493705604291740968148541706493339064733068223011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3192537578933460022321 : Int) * (25768271273290544002296661080269378340112548963295 : Int) * (118222556919055387486403527493705604291740968148541706493339064733068223011 : Int) = (11752310626304517216761997585456019805822943313248354869205650872815385 : Int) * 4590394995619886561899569 * 180280324290836841591240556820069368953701162633733 := rfl
  have hBridge23 : ((q11EdgeS002G017082F01LogY ^ 2) * q11EdgeS002G017082F01LogH3) = N3.frac (11752310626304517216761997585456019805822943313248354869205650872815385) (118222556919055387486403527493705604291740968148541706493339064733068223011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118222556919055387486403527493705604291740968148541706493339064733068223011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (591112784595276937432017637468528021458704840742708532466695323665341115055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 118222556919055387486403527493705604291740968148541706493339064733068223011 + (11752310626304517216761997585456019805822943313248354869205650872815385 : Int) * 5) * (591112784595276937432017637468528021458704840742708532466695323665341115055 : Int) = (118281318472186910072487337481632884390770082865107948267685092987432299936 : Int) * 5 * 118222556919055387486403527493705604291740968148541706493339064733068223011 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082F01LogY ^ 2) * q11EdgeS002G017082F01LogH3)) = N3.frac (118281318472186910072487337481632884390770082865107948267685092987432299936) (591112784595276937432017637468528021458704840742708532466695323665341115055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (591112784595276937432017637468528021458704840742708532466695323665341115055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (591112784595276937432017637468528021458704840742708532466695323665341115055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118281318472186910072487337481632884390770082865107948267685092987432299936 : Int) * 591112784595276937432017637468528021458704840742708532466695323665341115055 = (118281318472186910072487337481632884390770082865107948267685092987432299936 : Int) * 591112784595276937432017637468528021458704840742708532466695323665341115055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082F01LogY ^ 2) * q11EdgeS002G017082F01LogH3)) = q11EdgeS002G017082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F01LogY ^ 2) 2 3 q11EdgeS002G017082F01LogH3 q11EdgeS002G017082F01LogH2 q11EdgeS002G017082F01LogH3_exact hBridge32
theorem q11EdgeS002G017082F01LogH1_exact : hsum (q11EdgeS002G017082F01LogY ^ 2) 1 5 = q11EdgeS002G017082F01LogH1 := by
  have hBridge1 : q11EdgeS002G017082F01LogY = N3.frac (-56502544889) (2142520710663) := rfl
  have hInt2 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56502544889 : Int) * (-56502544889 : Int) * (4590394995619886561899569 : Int) = (3192537578933460022321 : Int) * 2142520710663 * 2142520710663 := rfl
  have hBridge6 : (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) = N3.frac (3192537578933460022321) (4590394995619886561899569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F01LogY ^ 2) = (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) := pow_two q11EdgeS002G017082F01LogY
  have hBridge8 : (q11EdgeS002G017082F01LogY ^ 2) = N3.frac (3192537578933460022321) (4590394995619886561899569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F01LogH1 = N3.frac (904858006971806661795263544064929816795253176418662087269425090961288527266264365857830907388175221) (2713441168253095225964508649900189763631784555201698361156549150841501092580414014042656517383911295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F01LogH2 = N3.frac (118281318472186910072487337481632884390770082865107948267685092987432299936) (591112784595276937432017637468528021458704840742708532466695323665341115055) := rfl
  have hInt19 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (591112784595276937432017637468528021458704840742708532466695323665341115055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2713441168253095225964508649900189763631784555201698361156549150841501092580414014042656517383911295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3192537578933460022321 : Int) * (118281318472186910072487337481632884390770082865107948267685092987432299936 : Int) * (2713441168253095225964508649900189763631784555201698361156549150841501092580414014042656517383911295 : Int) = (377617554108253140427327431533228917991658018095966883908707347454829739459694510278734926871456 : Int) * 4590394995619886561899569 * 591112784595276937432017637468528021458704840742708532466695323665341115055 := rfl
  have hBridge23 : ((q11EdgeS002G017082F01LogY ^ 2) * q11EdgeS002G017082F01LogH2) = N3.frac (377617554108253140427327431533228917991658018095966883908707347454829739459694510278734926871456) (2713441168253095225964508649900189763631784555201698361156549150841501092580414014042656517383911295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2713441168253095225964508649900189763631784555201698361156549150841501092580414014042656517383911295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2713441168253095225964508649900189763631784555201698361156549150841501092580414014042656517383911295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2713441168253095225964508649900189763631784555201698361156549150841501092580414014042656517383911295 + (377617554108253140427327431533228917991658018095966883908707347454829739459694510278734926871456 : Int) * 3) * (2713441168253095225964508649900189763631784555201698361156549150841501092580414014042656517383911295 : Int) = (904858006971806661795263544064929816795253176418662087269425090961288527266264365857830907388175221 : Int) * 3 * 2713441168253095225964508649900189763631784555201698361156549150841501092580414014042656517383911295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082F01LogY ^ 2) * q11EdgeS002G017082F01LogH2)) = N3.frac (904858006971806661795263544064929816795253176418662087269425090961288527266264365857830907388175221) (2713441168253095225964508649900189763631784555201698361156549150841501092580414014042656517383911295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2713441168253095225964508649900189763631784555201698361156549150841501092580414014042656517383911295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2713441168253095225964508649900189763631784555201698361156549150841501092580414014042656517383911295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (904858006971806661795263544064929816795253176418662087269425090961288527266264365857830907388175221 : Int) * 2713441168253095225964508649900189763631784555201698361156549150841501092580414014042656517383911295 = (904858006971806661795263544064929816795253176418662087269425090961288527266264365857830907388175221 : Int) * 2713441168253095225964508649900189763631784555201698361156549150841501092580414014042656517383911295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082F01LogY ^ 2) * q11EdgeS002G017082F01LogH2)) = q11EdgeS002G017082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F01LogY ^ 2) 1 4 q11EdgeS002G017082F01LogH2 q11EdgeS002G017082F01LogH1 q11EdgeS002G017082F01LogH2_exact hBridge32
theorem q11EdgeS002G017082F01LogH0_exact : hsum (q11EdgeS002G017082F01LogY ^ 2) 0 6 = q11EdgeS002G017082F01LogH0 := by
  have hBridge1 : q11EdgeS002G017082F01LogY = N3.frac (-56502544889) (2142520710663) := rfl
  have hInt2 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-56502544889 : Int) * (-56502544889 : Int) * (4590394995619886561899569 : Int) = (3192537578933460022321 : Int) * 2142520710663 * 2142520710663 := rfl
  have hBridge6 : (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) = N3.frac (3192537578933460022321) (4590394995619886561899569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F01LogY ^ 2) = (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) := pow_two q11EdgeS002G017082F01LogY
  have hBridge8 : (q11EdgeS002G017082F01LogY ^ 2) = N3.frac (3192537578933460022321) (4590394995619886561899569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082F01LogH0 = N3.frac (12458655552848843262760753043675941985410451980874950413894940057965405938219955644963716303105285937130670659536740313839796) (12455766759657986935231035689648964134892625552623350976250101892489232482458008256520023949375815412155656495073134194731855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082F01LogH1 = N3.frac (904858006971806661795263544064929816795253176418662087269425090961288527266264365857830907388175221) (2713441168253095225964508649900189763631784555201698361156549150841501092580414014042656517383911295) := rfl
  have hInt19 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2713441168253095225964508649900189763631784555201698361156549150841501092580414014042656517383911295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12455766759657986935231035689648964134892625552623350976250101892489232482458008256520023949375815412155656495073134194731855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3192537578933460022321 : Int) * (904858006971806661795263544064929816795253176418662087269425090961288527266264365857830907388175221 : Int) * (12455766759657986935231035689648964134892625552623350976250101892489232482458008256520023949375815412155656495073134194731855 : Int) = (2888793190856327529717354026977850517826428251599437644838165476173455761947388443692353729470524975014164463606119107941 : Int) * 4590394995619886561899569 * 2713441168253095225964508649900189763631784555201698361156549150841501092580414014042656517383911295 := rfl
  have hBridge23 : ((q11EdgeS002G017082F01LogY ^ 2) * q11EdgeS002G017082F01LogH1) = N3.frac (2888793190856327529717354026977850517826428251599437644838165476173455761947388443692353729470524975014164463606119107941) (12455766759657986935231035689648964134892625552623350976250101892489232482458008256520023949375815412155656495073134194731855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12455766759657986935231035689648964134892625552623350976250101892489232482458008256520023949375815412155656495073134194731855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12455766759657986935231035689648964134892625552623350976250101892489232482458008256520023949375815412155656495073134194731855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12455766759657986935231035689648964134892625552623350976250101892489232482458008256520023949375815412155656495073134194731855 + (2888793190856327529717354026977850517826428251599437644838165476173455761947388443692353729470524975014164463606119107941 : Int) * 1) * (12455766759657986935231035689648964134892625552623350976250101892489232482458008256520023949375815412155656495073134194731855 : Int) = (12458655552848843262760753043675941985410451980874950413894940057965405938219955644963716303105285937130670659536740313839796 : Int) * 1 * 12455766759657986935231035689648964134892625552623350976250101892489232482458008256520023949375815412155656495073134194731855 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082F01LogY ^ 2) * q11EdgeS002G017082F01LogH1)) = N3.frac (12458655552848843262760753043675941985410451980874950413894940057965405938219955644963716303105285937130670659536740313839796) (12455766759657986935231035689648964134892625552623350976250101892489232482458008256520023949375815412155656495073134194731855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12455766759657986935231035689648964134892625552623350976250101892489232482458008256520023949375815412155656495073134194731855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12455766759657986935231035689648964134892625552623350976250101892489232482458008256520023949375815412155656495073134194731855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12458655552848843262760753043675941985410451980874950413894940057965405938219955644963716303105285937130670659536740313839796 : Int) * 12455766759657986935231035689648964134892625552623350976250101892489232482458008256520023949375815412155656495073134194731855 = (12458655552848843262760753043675941985410451980874950413894940057965405938219955644963716303105285937130670659536740313839796 : Int) * 12455766759657986935231035689648964134892625552623350976250101892489232482458008256520023949375815412155656495073134194731855 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082F01LogY ^ 2) * q11EdgeS002G017082F01LogH1)) = q11EdgeS002G017082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082F01LogY ^ 2) 0 5 q11EdgeS002G017082F01LogH1 q11EdgeS002G017082F01LogH0 q11EdgeS002G017082F01LogH1_exact hBridge32
theorem q11EdgeS002G017082F01LogP0_exact : (q11EdgeS002G017082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G017082F01LogP0 := by
  have hBridge1 : q11EdgeS002G017082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G017082F01LogP1_exact : (q11EdgeS002G017082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G017082F01LogP1 := by
  have hBridge1 : q11EdgeS002G017082F01LogP1 = N3.frac (3192537578933460022321) (4590394995619886561899569) := rfl
  have hBridge2 : q11EdgeS002G017082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082F01LogY = N3.frac (-56502544889) (2142520710663) := rfl
  have hInt4 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56502544889 : Int) * (-56502544889 : Int) * (4590394995619886561899569 : Int) = (3192537578933460022321 : Int) * 2142520710663 * 2142520710663 := rfl
  have hBridge8 : (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) = N3.frac (3192537578933460022321) (4590394995619886561899569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F01LogY ^ 2) = (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) := pow_two q11EdgeS002G017082F01LogY
  have hBridge10 : (q11EdgeS002G017082F01LogY ^ 2) = N3.frac (3192537578933460022321) (4590394995619886561899569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3192537578933460022321 : Int) * (4590394995619886561899569 : Int) = (3192537578933460022321 : Int) * 1 * 4590394995619886561899569 := rfl
  have hBridge15 : (q11EdgeS002G017082F01LogP0 * (q11EdgeS002G017082F01LogY ^ 2)) = N3.frac (3192537578933460022321) (4590394995619886561899569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3192537578933460022321 : Int) * 4590394995619886561899569 = (3192537578933460022321 : Int) * 4590394995619886561899569 := rfl
  have hBridge19 : (q11EdgeS002G017082F01LogP0 * (q11EdgeS002G017082F01LogY ^ 2)) = q11EdgeS002G017082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F01LogY ^ 2) 0 q11EdgeS002G017082F01LogP0 q11EdgeS002G017082F01LogP1 q11EdgeS002G017082F01LogP0_exact hBridge19
theorem q11EdgeS002G017082F01LogP2_exact : (q11EdgeS002G017082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G017082F01LogP2 := by
  have hBridge1 : q11EdgeS002G017082F01LogP2 = N3.frac (10192296192902318482512370170347521818227041) (21071726215812098367807337810137978189393642385761) := rfl
  have hBridge2 : q11EdgeS002G017082F01LogP1 = N3.frac (3192537578933460022321) (4590394995619886561899569) := rfl
  have hBridge3 : q11EdgeS002G017082F01LogY = N3.frac (-56502544889) (2142520710663) := rfl
  have hInt4 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56502544889 : Int) * (-56502544889 : Int) * (4590394995619886561899569 : Int) = (3192537578933460022321 : Int) * 2142520710663 * 2142520710663 := rfl
  have hBridge8 : (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) = N3.frac (3192537578933460022321) (4590394995619886561899569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F01LogY ^ 2) = (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) := pow_two q11EdgeS002G017082F01LogY
  have hBridge10 : (q11EdgeS002G017082F01LogY ^ 2) = N3.frac (3192537578933460022321) (4590394995619886561899569) := hBridge9.trans hBridge8
  have hInt11 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21071726215812098367807337810137978189393642385761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3192537578933460022321 : Int) * (3192537578933460022321 : Int) * (21071726215812098367807337810137978189393642385761 : Int) = (10192296192902318482512370170347521818227041 : Int) * 4590394995619886561899569 * 4590394995619886561899569 := rfl
  have hBridge15 : (q11EdgeS002G017082F01LogP1 * (q11EdgeS002G017082F01LogY ^ 2)) = N3.frac (10192296192902318482512370170347521818227041) (21071726215812098367807337810137978189393642385761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21071726215812098367807337810137978189393642385761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21071726215812098367807337810137978189393642385761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10192296192902318482512370170347521818227041 : Int) * 21071726215812098367807337810137978189393642385761 = (10192296192902318482512370170347521818227041 : Int) * 21071726215812098367807337810137978189393642385761 := rfl
  have hBridge19 : (q11EdgeS002G017082F01LogP1 * (q11EdgeS002G017082F01LogY ^ 2)) = q11EdgeS002G017082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F01LogY ^ 2) 1 q11EdgeS002G017082F01LogP1 q11EdgeS002G017082F01LogP2 q11EdgeS002G017082F01LogP1_exact hBridge19
theorem q11EdgeS002G017082F01LogP3_exact : (q11EdgeS002G017082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G017082F01LogP3 := by
  have hBridge1 : q11EdgeS002G017082F01LogP3 = N3.frac (32539288611461089670473519151139372631235926017015946196505782161) (96727546570136226125239249767577312602333519394261396221822871145237637009) := rfl
  have hBridge2 : q11EdgeS002G017082F01LogP2 = N3.frac (10192296192902318482512370170347521818227041) (21071726215812098367807337810137978189393642385761) := rfl
  have hBridge3 : q11EdgeS002G017082F01LogY = N3.frac (-56502544889) (2142520710663) := rfl
  have hInt4 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56502544889 : Int) * (-56502544889 : Int) * (4590394995619886561899569 : Int) = (3192537578933460022321 : Int) * 2142520710663 * 2142520710663 := rfl
  have hBridge8 : (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) = N3.frac (3192537578933460022321) (4590394995619886561899569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F01LogY ^ 2) = (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) := pow_two q11EdgeS002G017082F01LogY
  have hBridge10 : (q11EdgeS002G017082F01LogY ^ 2) = N3.frac (3192537578933460022321) (4590394995619886561899569) := hBridge9.trans hBridge8
  have hInt11 : (21071726215812098367807337810137978189393642385761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96727546570136226125239249767577312602333519394261396221822871145237637009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10192296192902318482512370170347521818227041 : Int) * (3192537578933460022321 : Int) * (96727546570136226125239249767577312602333519394261396221822871145237637009 : Int) = (32539288611461089670473519151139372631235926017015946196505782161 : Int) * 21071726215812098367807337810137978189393642385761 * 4590394995619886561899569 := rfl
  have hBridge15 : (q11EdgeS002G017082F01LogP2 * (q11EdgeS002G017082F01LogY ^ 2)) = N3.frac (32539288611461089670473519151139372631235926017015946196505782161) (96727546570136226125239249767577312602333519394261396221822871145237637009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96727546570136226125239249767577312602333519394261396221822871145237637009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96727546570136226125239249767577312602333519394261396221822871145237637009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32539288611461089670473519151139372631235926017015946196505782161 : Int) * 96727546570136226125239249767577312602333519394261396221822871145237637009 = (32539288611461089670473519151139372631235926017015946196505782161 : Int) * 96727546570136226125239249767577312602333519394261396221822871145237637009 := rfl
  have hBridge19 : (q11EdgeS002G017082F01LogP2 * (q11EdgeS002G017082F01LogY ^ 2)) = q11EdgeS002G017082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F01LogY ^ 2) 2 q11EdgeS002G017082F01LogP2 q11EdgeS002G017082F01LogP3 q11EdgeS002G017082F01LogP2_exact hBridge19
theorem q11EdgeS002G017082F01LogP4_exact : (q11EdgeS002G017082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G017082F01LogP4 := by
  have hBridge1 : q11EdgeS002G017082F01LogP4 = N3.frac (103882901683851095331378276804138302362027410141886699659231691605677768526212623615681) (444017645714142855157828688165485597685201109033005186371071679228609269694976838661525611935549121) := rfl
  have hBridge2 : q11EdgeS002G017082F01LogP3 = N3.frac (32539288611461089670473519151139372631235926017015946196505782161) (96727546570136226125239249767577312602333519394261396221822871145237637009) := rfl
  have hBridge3 : q11EdgeS002G017082F01LogY = N3.frac (-56502544889) (2142520710663) := rfl
  have hInt4 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56502544889 : Int) * (-56502544889 : Int) * (4590394995619886561899569 : Int) = (3192537578933460022321 : Int) * 2142520710663 * 2142520710663 := rfl
  have hBridge8 : (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) = N3.frac (3192537578933460022321) (4590394995619886561899569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F01LogY ^ 2) = (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) := pow_two q11EdgeS002G017082F01LogY
  have hBridge10 : (q11EdgeS002G017082F01LogY ^ 2) = N3.frac (3192537578933460022321) (4590394995619886561899569) := hBridge9.trans hBridge8
  have hInt11 : (96727546570136226125239249767577312602333519394261396221822871145237637009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (444017645714142855157828688165485597685201109033005186371071679228609269694976838661525611935549121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32539288611461089670473519151139372631235926017015946196505782161 : Int) * (3192537578933460022321 : Int) * (444017645714142855157828688165485597685201109033005186371071679228609269694976838661525611935549121 : Int) = (103882901683851095331378276804138302362027410141886699659231691605677768526212623615681 : Int) * 96727546570136226125239249767577312602333519394261396221822871145237637009 * 4590394995619886561899569 := rfl
  have hBridge15 : (q11EdgeS002G017082F01LogP3 * (q11EdgeS002G017082F01LogY ^ 2)) = N3.frac (103882901683851095331378276804138302362027410141886699659231691605677768526212623615681) (444017645714142855157828688165485597685201109033005186371071679228609269694976838661525611935549121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (444017645714142855157828688165485597685201109033005186371071679228609269694976838661525611935549121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (444017645714142855157828688165485597685201109033005186371071679228609269694976838661525611935549121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103882901683851095331378276804138302362027410141886699659231691605677768526212623615681 : Int) * 444017645714142855157828688165485597685201109033005186371071679228609269694976838661525611935549121 = (103882901683851095331378276804138302362027410141886699659231691605677768526212623615681 : Int) * 444017645714142855157828688165485597685201109033005186371071679228609269694976838661525611935549121 := rfl
  have hBridge19 : (q11EdgeS002G017082F01LogP3 * (q11EdgeS002G017082F01LogY ^ 2)) = q11EdgeS002G017082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F01LogY ^ 2) 3 q11EdgeS002G017082F01LogP3 q11EdgeS002G017082F01LogP4 q11EdgeS002G017082F01LogP3_exact hBridge19
theorem q11EdgeS002G017082F01LogP5_exact : (q11EdgeS002G017082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G017082F01LogP5 := by
  have hBridge1 : q11EdgeS002G017082F01LogP5 = N3.frac (331650067434344633326463403163365941357184123412020753774356350500592872119066037049843729474503557985615601) (2038216378853125134855987658306194131164247817702002887022743946043692588038583169248731191716042521989107426466512868228849) := rfl
  have hBridge2 : q11EdgeS002G017082F01LogP4 = N3.frac (103882901683851095331378276804138302362027410141886699659231691605677768526212623615681) (444017645714142855157828688165485597685201109033005186371071679228609269694976838661525611935549121) := rfl
  have hBridge3 : q11EdgeS002G017082F01LogY = N3.frac (-56502544889) (2142520710663) := rfl
  have hInt4 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56502544889 : Int) * (-56502544889 : Int) * (4590394995619886561899569 : Int) = (3192537578933460022321 : Int) * 2142520710663 * 2142520710663 := rfl
  have hBridge8 : (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) = N3.frac (3192537578933460022321) (4590394995619886561899569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F01LogY ^ 2) = (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) := pow_two q11EdgeS002G017082F01LogY
  have hBridge10 : (q11EdgeS002G017082F01LogY ^ 2) = N3.frac (3192537578933460022321) (4590394995619886561899569) := hBridge9.trans hBridge8
  have hInt11 : (444017645714142855157828688165485597685201109033005186371071679228609269694976838661525611935549121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2038216378853125134855987658306194131164247817702002887022743946043692588038583169248731191716042521989107426466512868228849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103882901683851095331378276804138302362027410141886699659231691605677768526212623615681 : Int) * (3192537578933460022321 : Int) * (2038216378853125134855987658306194131164247817702002887022743946043692588038583169248731191716042521989107426466512868228849 : Int) = (331650067434344633326463403163365941357184123412020753774356350500592872119066037049843729474503557985615601 : Int) * 444017645714142855157828688165485597685201109033005186371071679228609269694976838661525611935549121 * 4590394995619886561899569 := rfl
  have hBridge15 : (q11EdgeS002G017082F01LogP4 * (q11EdgeS002G017082F01LogY ^ 2)) = N3.frac (331650067434344633326463403163365941357184123412020753774356350500592872119066037049843729474503557985615601) (2038216378853125134855987658306194131164247817702002887022743946043692588038583169248731191716042521989107426466512868228849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2038216378853125134855987658306194131164247817702002887022743946043692588038583169248731191716042521989107426466512868228849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2038216378853125134855987658306194131164247817702002887022743946043692588038583169248731191716042521989107426466512868228849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (331650067434344633326463403163365941357184123412020753774356350500592872119066037049843729474503557985615601 : Int) * 2038216378853125134855987658306194131164247817702002887022743946043692588038583169248731191716042521989107426466512868228849 = (331650067434344633326463403163365941357184123412020753774356350500592872119066037049843729474503557985615601 : Int) * 2038216378853125134855987658306194131164247817702002887022743946043692588038583169248731191716042521989107426466512868228849 := rfl
  have hBridge19 : (q11EdgeS002G017082F01LogP4 * (q11EdgeS002G017082F01LogY ^ 2)) = q11EdgeS002G017082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F01LogY ^ 2) 4 q11EdgeS002G017082F01LogP4 q11EdgeS002G017082F01LogP5 q11EdgeS002G017082F01LogP4_exact hBridge19
theorem q11EdgeS002G017082F01LogP6_exact : (q11EdgeS002G017082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G017082F01LogP6 := by
  have hBridge1 : q11EdgeS002G017082F01LogP6 = N3.frac (1058805303339961369047390053067736929545019827886634102214409693234007779454758335477163246889238942468611766493201034706385829921) (9356218265477872402646278926127590061397872432079579708309094998656489816023665949949619126381064209170177331855614542935909386278436881958046466081) := rfl
  have hBridge2 : q11EdgeS002G017082F01LogP5 = N3.frac (331650067434344633326463403163365941357184123412020753774356350500592872119066037049843729474503557985615601) (2038216378853125134855987658306194131164247817702002887022743946043692588038583169248731191716042521989107426466512868228849) := rfl
  have hBridge3 : q11EdgeS002G017082F01LogY = N3.frac (-56502544889) (2142520710663) := rfl
  have hInt4 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-56502544889 : Int) * (-56502544889 : Int) * (4590394995619886561899569 : Int) = (3192537578933460022321 : Int) * 2142520710663 * 2142520710663 := rfl
  have hBridge8 : (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) = N3.frac (3192537578933460022321) (4590394995619886561899569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F01LogY ^ 2) = (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) := pow_two q11EdgeS002G017082F01LogY
  have hBridge10 : (q11EdgeS002G017082F01LogY ^ 2) = N3.frac (3192537578933460022321) (4590394995619886561899569) := hBridge9.trans hBridge8
  have hInt11 : (2038216378853125134855987658306194131164247817702002887022743946043692588038583169248731191716042521989107426466512868228849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9356218265477872402646278926127590061397872432079579708309094998656489816023665949949619126381064209170177331855614542935909386278436881958046466081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (331650067434344633326463403163365941357184123412020753774356350500592872119066037049843729474503557985615601 : Int) * (3192537578933460022321 : Int) * (9356218265477872402646278926127590061397872432079579708309094998656489816023665949949619126381064209170177331855614542935909386278436881958046466081 : Int) = (1058805303339961369047390053067736929545019827886634102214409693234007779454758335477163246889238942468611766493201034706385829921 : Int) * 2038216378853125134855987658306194131164247817702002887022743946043692588038583169248731191716042521989107426466512868228849 * 4590394995619886561899569 := rfl
  have hBridge15 : (q11EdgeS002G017082F01LogP5 * (q11EdgeS002G017082F01LogY ^ 2)) = N3.frac (1058805303339961369047390053067736929545019827886634102214409693234007779454758335477163246889238942468611766493201034706385829921) (9356218265477872402646278926127590061397872432079579708309094998656489816023665949949619126381064209170177331855614542935909386278436881958046466081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9356218265477872402646278926127590061397872432079579708309094998656489816023665949949619126381064209170177331855614542935909386278436881958046466081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9356218265477872402646278926127590061397872432079579708309094998656489816023665949949619126381064209170177331855614542935909386278436881958046466081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1058805303339961369047390053067736929545019827886634102214409693234007779454758335477163246889238942468611766493201034706385829921 : Int) * 9356218265477872402646278926127590061397872432079579708309094998656489816023665949949619126381064209170177331855614542935909386278436881958046466081 = (1058805303339961369047390053067736929545019827886634102214409693234007779454758335477163246889238942468611766493201034706385829921 : Int) * 9356218265477872402646278926127590061397872432079579708309094998656489816023665949949619126381064209170177331855614542935909386278436881958046466081 := rfl
  have hBridge19 : (q11EdgeS002G017082F01LogP5 * (q11EdgeS002G017082F01LogY ^ 2)) = q11EdgeS002G017082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F01LogY ^ 2) 5 q11EdgeS002G017082F01LogP5 q11EdgeS002G017082F01LogP6 q11EdgeS002G017082F01LogP5_exact hBridge19
def q11EdgeS002G017082F01LogPositive : QI := ⟨((1495243729773 : Rat) / 549755813888), ((747621864887 : Rat) / 274877906944)⟩
theorem q11EdgeS002G017082F01LogPositive_exact : logPos q11EdgeS002G017082F01LogArgument q11EdgeS002G017082F01LogK = q11EdgeS002G017082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G017082F01LogArgument q11EdgeS002G017082F01LogK q11EdgeS002G017082F01LogDown q11EdgeS002G017082F01LogUp q11EdgeS002G017082F01LogY q11EdgeS002G017082F01LogH0 q11EdgeS002G017082F01LogP6 q11EdgeS002G017082F01LogPositive
    q11EdgeS002G017082F01LogDown_exact q11EdgeS002G017082F01LogUp_exact q11EdgeS002G017082F01LogY_exact q11EdgeS002G017082F01LogH0_exact q11EdgeS002G017082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F01LogDown = N3.frac (1043009082887) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G017082F01LogUp = N3.frac (130376135361) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G017082F01LogY = N3.frac (-56502544889) (2142520710663) := rfl
  have hBridge7 : q11EdgeS002G017082F01LogH0 = N3.frac (12458655552848843262760753043675941985410451980874950413894940057965405938219955644963716303105285937130670659536740313839796) (12455766759657986935231035689648964134892625552623350976250101892489232482458008256520023949375815412155656495073134194731855) := rfl
  have hBridge8 : q11EdgeS002G017082F01LogP6 = N3.frac (1058805303339961369047390053067736929545019827886634102214409693234007779454758335477163246889238942468611766493201034706385829921) (9356218265477872402646278926127590061397872432079579708309094998656489816023665949949619126381064209170177331855614542935909386278436881958046466081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1043009082887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1043009082886 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G017082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2142520710663 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2142520710662 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-56502544889 : Int) * 1 < (0 : Int) * 2142520710663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56502544888 rfl
  have hBridge16 : q11EdgeS002G017082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G017082F01LogY) = N3.frac (56502544889) (2142520710663) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-56502544889) (2142520710663))
  have hInt18 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12455766759657986935231035689648964134892625552623350976250101892489232482458008256520023949375815412155656495073134194731855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26686738249755002887295167937880214951291947094204535037603843141522191600391355530814803315306451972116845402599403233055660205324269865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-56502544889 : Int) * (12458655552848843262760753043675941985410451980874950413894940057965405938219955644963716303105285937130670659536740313839796 : Int) * (26686738249755002887295167937880214951291947094204535037603843141522191600391355530814803315306451972116845402599403233055660205324269865 : Int) = (-703945744631430878285864670917743289600013846139165855256747979955154611033380204585151327192467548755906150799149905527469021444602644 : Int) * 2142520710663 * 12455766759657986935231035689648964134892625552623350976250101892489232482458008256520023949375815412155656495073134194731855 := rfl
  have hBridge22 : (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogH0) = N3.frac (-703945744631430878285864670917743289600013846139165855256747979955154611033380204585151327192467548755906150799149905527469021444602644) (26686738249755002887295167937880214951291947094204535037603843141522191600391355530814803315306451972116845402599403233055660205324269865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26686738249755002887295167937880214951291947094204535037603843141522191600391355530814803315306451972116845402599403233055660205324269865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26686738249755002887295167937880214951291947094204535037603843141522191600391355530814803315306451972116845402599403233055660205324269865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-703945744631430878285864670917743289600013846139165855256747979955154611033380204585151327192467548755906150799149905527469021444602644 : Int) * (26686738249755002887295167937880214951291947094204535037603843141522191600391355530814803315306451972116845402599403233055660205324269865 : Int) = (-1407891489262861756571729341835486579200027692278331710513495959910309222066760409170302654384935097511812301598299811054938042889205288 : Int) * 1 * 26686738249755002887295167937880214951291947094204535037603843141522191600391355530814803315306451972116845402599403233055660205324269865 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogH0)) = N3.frac (-1407891489262861756571729341835486579200027692278331710513495959910309222066760409170302654384935097511812301598299811054938042889205288) (26686738249755002887295167937880214951291947094204535037603843141522191600391355530814803315306451972116845402599403233055660205324269865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9356218265477872402646278926127590061397872432079579708309094998656489816023665949949619126381064209170177331855614542935909386278436881958046466081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20045891407269792379418940806619404736957705446375357315616756462587881590844046895912572959700134900777522418553024459037642504751448769125543557459039844521703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56502544889 : Int) * (1058805303339961369047390053067736929545019827886634102214409693234007779454758335477163246889238942468611766493201034706385829921 : Int) * (20045891407269792379418940806619404736957705446375357315616756462587881590844046895912572959700134900777522418553024459037642504751448769125543557459039844521703 : Int) = (59825194180677428882126051641751898019260513171559597363487897994591244140017694794945337591740212957879624809795677576798812290064821823769 : Int) * 2142520710663 * 9356218265477872402646278926127590061397872432079579708309094998656489816023665949949619126381064209170177331855614542935909386278436881958046466081 := rfl
  have hBridge32 : ((-q11EdgeS002G017082F01LogY) * q11EdgeS002G017082F01LogP6) = N3.frac (59825194180677428882126051641751898019260513171559597363487897994591244140017694794945337591740212957879624809795677576798812290064821823769) (20045891407269792379418940806619404736957705446375357315616756462587881590844046895912572959700134900777522418553024459037642504751448769125543557459039844521703) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2142520710663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-56502544889 : Int) * (-56502544889 : Int) * (4590394995619886561899569 : Int) = (3192537578933460022321 : Int) * 2142520710663 * 2142520710663 := rfl
  have hBridge37 : (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) = N3.frac (3192537578933460022321) (4590394995619886561899569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G017082F01LogY ^ 2) = (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogY) := pow_two q11EdgeS002G017082F01LogY
  have hBridge39 : (q11EdgeS002G017082F01LogY ^ 2) = N3.frac (3192537578933460022321) (4590394995619886561899569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4590394995619886561899569 - (3192537578933460022321 : Int) * 1) * (4590394995619886561899569 : Int) = (4587202458040953101877248 : Int) * 1 * 4590394995619886561899569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G017082F01LogY ^ 2)) = N3.frac (4587202458040953101877248) (4590394995619886561899569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20045891407269792379418940806619404736957705446375357315616756462587881590844046895912572959700134900777522418553024459037642504751448769125543557459039844521703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4590394995619886561899569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20031949848497182666807280555583275029589561177145683892218734559714204963404307724131748906065583592186327403943548754526200343127812094757588905781748329086976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4587202458040953101877248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (59825194180677428882126051641751898019260513171559597363487897994591244140017694794945337591740212957879624809795677576798812290064821823769 : Int) * 4590394995619886561899569 * (20031949848497182666807280555583275029589561177145683892218734559714204963404307724131748906065583592186327403943548754526200343127812094757588905781748329086976 : Int) = (59825194180677428882126051641751898019260513171559597363487897994591244140017694794945337591740212957879624809795677576798812290064821823769 : Int) * 20045891407269792379418940806619404736957705446375357315616756462587881590844046895912572959700134900777522418553024459037642504751448769125543557459039844521703 * (4587202458040953101877248 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G017082F01LogY) * q11EdgeS002G017082F01LogP6) / ((1 : Rat) - (q11EdgeS002G017082F01LogY ^ 2))) = N3.frac (59825194180677428882126051641751898019260513171559597363487897994591244140017694794945337591740212957879624809795677576798812290064821823769) (20031949848497182666807280555583275029589561177145683892218734559714204963404307724131748906065583592186327403943548754526200343127812094757588905781748329086976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20031949848497182666807280555583275029589561177145683892218734559714204963404307724131748906065583592186327403943548754526200343127812094757588905781748329086976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10015974924248591333403640277791637514794780588572841946109367279857102481702153862065874453032791796093163701971774377263100171563906047378794452890874164543488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (59825194180677428882126051641751898019260513171559597363487897994591244140017694794945337591740212957879624809795677576798812290064821823769 : Int) * (10015974924248591333403640277791637514794780588572841946109367279857102481702153862065874453032791796093163701971774377263100171563906047378794452890874164543488 : Int) = (59825194180677428882126051641751898019260513171559597363487897994591244140017694794945337591740212957879624809795677576798812290064821823769 : Int) * 1 * 20031949848497182666807280555583275029589561177145683892218734559714204963404307724131748906065583592186327403943548754526200343127812094757588905781748329086976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G017082F01LogY) * q11EdgeS002G017082F01LogP6) / ((1 : Rat) - (q11EdgeS002G017082F01LogY ^ 2)))) = N3.frac (59825194180677428882126051641751898019260513171559597363487897994591244140017694794945337591740212957879624809795677576798812290064821823769) (10015974924248591333403640277791637514794780588572841946109367279857102481702153862065874453032791796093163701971774377263100171563906047378794452890874164543488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G017082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G017082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G017082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G017082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((130376135361 : Int) * 1099511627776 - (1043009082887 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G017082F01LogUp - q11EdgeS002G017082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1043009082887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1043009082887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1043009082887 : Int) = (1 : Int) * 1099511627776 * (1043009082887 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G017082F01LogUp - q11EdgeS002G017082F01LogDown) / q11EdgeS002G017082F01LogDown) = N3.frac (1) (1043009082887) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (26686738249755002887295167937880214951291947094204535037603843141522191600391355530814803315306451972116845402599403233055660205324269865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10015974924248591333403640277791637514794780588572841946109367279857102481702153862065874453032791796093163701971774377263100171563906047378794452890874164543488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (550878620833672523337200215278540063313712932371506307036015200392140636493618462413623094916803548785124003608447590749470509436014832605833694908998079049891840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1407891489262861756571729341835486579200027692278331710513495959910309222066760409170302654384935097511812301598299811054938042889205288 : Int) * 10015974924248591333403640277791637514794780588572841946109367279857102481702153862065874453032791796093163701971774377263100171563906047378794452890874164543488 - (59825194180677428882126051641751898019260513171559597363487897994591244140017694794945337591740212957879624809795677576798812290064821823769 : Int) * 26686738249755002887295167937880214951291947094204535037603843141522191600391355530814803315306451972116845402599403233055660205324269865) * (550878620833672523337200215278540063313712932371506307036015200392140636493618462413623094916803548785124003608447590749470509436014832605833694908998079049891840 : Int) = (-29062274850906919119824056623814895574007135837067683920406485209482905050835324407980146628280501370399349413177571101559022281687721882138603342933069618500703 : Int) * 26686738249755002887295167937880214951291947094204535037603843141522191600391355530814803315306451972116845402599403233055660205324269865 * 10015974924248591333403640277791637514794780588572841946109367279857102481702153862065874453032791796093163701971774377263100171563906047378794452890874164543488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082F01LogY) * q11EdgeS002G017082F01LogP6) / ((1 : Rat) - (q11EdgeS002G017082F01LogY ^ 2))))) = N3.frac (-29062274850906919119824056623814895574007135837067683920406485209482905050835324407980146628280501370399349413177571101559022281687721882138603342933069618500703) (550878620833672523337200215278540063313712932371506307036015200392140636493618462413623094916803548785124003608447590749470509436014832605833694908998079049891840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G017082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (550878620833672523337200215278540063313712932371506307036015200392140636493618462413623094916803548785124003608447590749470509436014832605833694908998079049891840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (52535879214637043317527791526655203181620877492094641402818222083295882844316335908281621448212008360397720681042441439578104919053538570960397234821136384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-29062274850906919119824056623814895574007135837067683920406485209482905050835324407980146628280501370399349413177571101559022281687721882138603342933069618500703 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 550878620833672523337200215278540063313712932371506307036015200392140636493618462413623094916803548785124003608447590749470509436014832605833694908998079049891840) * (52535879214637043317527791526655203181620877492094641402818222083295882844316335908281621448212008360397720681042441439578104919053538570960397234821136384000000000000000000000 : Int) = (142888791713289081042720599263099275009170882047958811321260058583917612317100655575692107028779814770129400137062375479753809072706448563933170298116346896853538315605740253137 : Int) * 550878620833672523337200215278540063313712932371506307036015200392140636493618462413623094916803548785124003608447590749470509436014832605833694908998079049891840 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082F01LogY) * q11EdgeS002G017082F01LogP6) / ((1 : Rat) - (q11EdgeS002G017082F01LogY ^ 2))))) + ((q11EdgeS002G017082F01LogK : Rat) * L2.lo)) = N3.frac (142888791713289081042720599263099275009170882047958811321260058583917612317100655575692107028779814770129400137062375479753809072706448563933170298116346896853538315605740253137) (52535879214637043317527791526655203181620877492094641402818222083295882844316335908281621448212008360397720681042441439578104919053538570960397234821136384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (26686738249755002887295167937880214951291947094204535037603843141522191600391355530814803315306451972116845402599403233055660205324269865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10015974924248591333403640277791637514794780588572841946109367279857102481702153862065874453032791796093163701971774377263100171563906047378794452890874164543488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (550878620833672523337200215278540063313712932371506307036015200392140636493618462413623094916803548785124003608447590749470509436014832605833694908998079049891840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1407891489262861756571729341835486579200027692278331710513495959910309222066760409170302654384935097511812301598299811054938042889205288 : Int) * 10015974924248591333403640277791637514794780588572841946109367279857102481702153862065874453032791796093163701971774377263100171563906047378794452890874164543488 + (59825194180677428882126051641751898019260513171559597363487897994591244140017694794945337591740212957879624809795677576798812290064821823769 : Int) * 26686738249755002887295167937880214951291947094204535037603843141522191600391355530814803315306451972116845402599403233055660205324269865) * (550878620833672523337200215278540063313712932371506307036015200392140636493618462413623094916803548785124003608447590749470509436014832605833694908998079049891840 : Int) = (-29062274850906919113243285263940378396973270156474975138287828760611349340851655628575109772878554942955362278086147676192263552610197348690733991025939217886113 : Int) * 26686738249755002887295167937880214951291947094204535037603843141522191600391355530814803315306451972116845402599403233055660205324269865 * 10015974924248591333403640277791637514794780588572841946109367279857102481702153862065874453032791796093163701971774377263100171563906047378794452890874164543488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082F01LogY) * q11EdgeS002G017082F01LogP6) / ((1 : Rat) - (q11EdgeS002G017082F01LogY ^ 2))))) = N3.frac (-29062274850906919113243285263940378396973270156474975138287828760611349340851655628575109772878554942955362278086147676192263552610197348690733991025939217886113) (550878620833672523337200215278540063313712932371506307036015200392140636493618462413623094916803548785124003608447590749470509436014832605833694908998079049891840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (550878620833672523337200215278540063313712932371506307036015200392140636493618462413623094916803548785124003608447590749470509436014832605833694908998079049891840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1043009082887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (550878620833672523337200215278540063313712932371506307036015200392140636493618462413623094916803548785124003608447590749470509436014832605833694908998079049891840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-29062274850906919113243285263940378396973270156474975138287828760611349340851655628575109772878554942955362278086147676192263552610197348690733991025939217886113 : Int) * 1043009082887 + (1 : Int) * 550878620833672523337200215278540063313712932371506307036015200392140636493618462413623094916803548785124003608447590749470509436014832605833694908998079049891840) * (550878620833672523337200215278540063313712932371506307036015200392140636493618462413623094916803548785124003608447590749470509436014832605833694908998079049891840 : Int) = (-29062274850378756291008922303699807577528426869418979074820341332979962855874623736997591203788699094380784467171675231236783738222579279920938172884611850021793 : Int) * 550878620833672523337200215278540063313712932371506307036015200392140636493618462413623094916803548785124003608447590749470509436014832605833694908998079049891840 * 1043009082887 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082F01LogY) * q11EdgeS002G017082F01LogP6) / ((1 : Rat) - (q11EdgeS002G017082F01LogY ^ 2))))) + ((q11EdgeS002G017082F01LogUp - q11EdgeS002G017082F01LogDown) / q11EdgeS002G017082F01LogDown)) = N3.frac (-29062274850378756291008922303699807577528426869418979074820341332979962855874623736997591203788699094380784467171675231236783738222579279920938172884611850021793) (550878620833672523337200215278540063313712932371506307036015200392140636493618462413623094916803548785124003608447590749470509436014832605833694908998079049891840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G017082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (550878620833672523337200215278540063313712932371506307036015200392140636493618462413623094916803548785124003608447590749470509436014832605833694908998079049891840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (52535879214637043317527791526655203181620877492094641402818222083295882844316335908281621448212008360397720681042441439578104919053538570960397234821136384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-29062274850378756291008922303699807577528426869418979074820341332979962855874623736997591203788699094380784467171675231236783738222579279920938172884611850021793 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 550878620833672523337200215278540063313712932371506307036015200392140636493618462413623094916803548785124003608447590749470509436014832605833694908998079049891840) * (52535879214637043317527791526655203181620877492094641402818222083295882844316335908281621448212008360397720681042441439578104919053538570960397234821136384000000000000000000000 : Int) = (142888791713339450575402889226196826172827832982250924157987295866288081164671528976623571984154177346201430903136852681736568029415254884620993327423952363591499586857036517423 : Int) * 550878620833672523337200215278540063313712932371506307036015200392140636493618462413623094916803548785124003608447590749470509436014832605833694908998079049891840 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082F01LogY) * q11EdgeS002G017082F01LogP6) / ((1 : Rat) - (q11EdgeS002G017082F01LogY ^ 2))))) + ((q11EdgeS002G017082F01LogUp - q11EdgeS002G017082F01LogDown) / q11EdgeS002G017082F01LogDown)) + ((q11EdgeS002G017082F01LogK : Rat) * L2.hi)) = N3.frac (142888791713339450575402889226196826172827832982250924157987295866288081164671528976623571984154177346201430903136852681736568029415254884620993327423952363591499586857036517423) (52535879214637043317527791526655203181620877492094641402818222083295882844316335908281621448212008360397720681042441439578104919053538570960397234821136384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (52535879214637043317527791526655203181620877492094641402818222083295882844316335908281621448212008360397720681042441439578104919053538570960397234821136384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2990487459546 : Int) * 52535879214637043317527791526655203181620877492094641402818222083295882844316335908281621448212008360397720681042441439578104919053538570960397234821136384000000000000000000000 ≤ (142888791713289081042720599263099275009170882047958811321260058583917612317100655575692107028779814770129400137062375479753809072706448563933170298116346896853538315605740253137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28860059030468395537446450731079478843493267126969686304435124109844897321676390023710731300451493236374306940017507842321862509096103226856408501171564392852689176109160333312 rfl
  have hInt115 : (142888791713289081042720599263099275009170882047958811321260058583917612317100655575692107028779814770129400137062375479753809072706448563933170298116346896853538315605740253137 : Int) * 1099511627776 < ((2990487459546 : Int)+1) * 52535879214637043317527791526655203181620877492094641402818222083295882844316335908281621448212008360397720681042441439578104919053538570960397234821136384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23675820184168647780081340795575724338127610365124955098383097973450985522639945884570890147760515124023413741024933597256242409957435344103988733649571991147310823890839666687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082F01LogY) * q11EdgeS002G017082F01LogP6) / ((1 : Rat) - (q11EdgeS002G017082F01LogY ^ 2))))) + ((q11EdgeS002G017082F01LogK : Rat) * L2.lo))) = N3.frac (2990487459546) 1099511627776 := root129_rdn_cert (2990487459546 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (52535879214637043317527791526655203181620877492094641402818222083295882844316335908281621448212008360397720681042441439578104919053538570960397234821136384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2990487459548 : Int)-1) * 52535879214637043317527791526655203181620877492094641402818222083295882844316335908281621448212008360397720681042441439578104919053538570960397234821136384000000000000000000000 < (142888791713339450575402889226196826172827832982250924157987295866288081164671528976623571984154177346201430903136852681736568029415254884620993327423952363591499586857036517423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31706066685652420992534110236321370282357393023104625756165652491498851061536161815393705327614660708477292259240301581086910883428327551720652216202450214011717071236914741247 rfl
  have hInt119 : (142888791713339450575402889226196826172827832982250924157987295866288081164671528976623571984154177346201430903136852681736568029415254884620993327423952363591499586857036517423 : Int) * 1099511627776 ≤ (2990487459548 : Int) * 52535879214637043317527791526655203181620877492094641402818222083295882844316335908281621448212008360397720681042441439578104919053538570960397234821136384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20829812528984622324993681290333832899263484468990015646652569591797031782780174092887916120597347651920428421802139858491194035625211019239745018618686169988282928763085258752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082F01LogY) * q11EdgeS002G017082F01LogP6) / ((1 : Rat) - (q11EdgeS002G017082F01LogY ^ 2))))) + ((q11EdgeS002G017082F01LogUp - q11EdgeS002G017082F01LogDown) / q11EdgeS002G017082F01LogDown)) + ((q11EdgeS002G017082F01LogK : Rat) * L2.hi))) = N3.frac (2990487459548) 1099511627776 := root129_rup_cert (2990487459548 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G017082F01LogPositive.lo = N3.frac (1495243729773) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G017082F01LogPositive.hi = N3.frac (747621864887) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2990487459546 : Int) * 549755813888 = (1495243729773 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G017082F01LogY) * q11EdgeS002G017082F01LogP6) / ((1 : Rat) - (q11EdgeS002G017082F01LogY ^ 2))))) + ((q11EdgeS002G017082F01LogK : Rat) * L2.lo))) = q11EdgeS002G017082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2990487459548 : Int) * 274877906944 = (747621864887 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G017082F01LogY * q11EdgeS002G017082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G017082F01LogY) * q11EdgeS002G017082F01LogP6) / ((1 : Rat) - (q11EdgeS002G017082F01LogY ^ 2))))) + ((q11EdgeS002G017082F01LogUp - q11EdgeS002G017082F01LogDown) / q11EdgeS002G017082F01LogDown)) + ((q11EdgeS002G017082F01LogK : Rat) * L2.hi))) = q11EdgeS002G017082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G017082F01LogValue : QI := ⟨((1495243729773 : Rat) / 549755813888), ((747621864887 : Rat) / 274877906944)⟩
theorem q11EdgeS002G017082F01LogValue_exact : logI q11EdgeS002G017082F01LogArgument = q11EdgeS002G017082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G017082F01LogArgument q11EdgeS002G017082F01LogK q11EdgeS002G017082F01LogPositive q11EdgeS002G017082F01LogValue q11EdgeS002G017082F01LogK_exact q11EdgeS002G017082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F01LogArgument = N3.frac (1498891575352774671426997924994327220010121) (98755654607637165478828668489528025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98755654607637165478828668489528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98755654607637165478828668489528024999999 rfl
  have hInt7 : (0 : Int) * 98755654607637165478828668489528025000000 < (1498891575352774671426997924994327220010121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1498891575352774671426997924994327220010120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G017082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082F01LogPositive.lo = N3.frac (1495243729773) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G017082F01LogPositive.hi = N3.frac (747621864887) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G017082F01LogValue.lo = N3.frac (1495243729773) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G017082F01LogValue.hi = N3.frac (747621864887) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1495243729773 : Int) * 549755813888 = (1495243729773 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G017082F01LogPositive.lo = q11EdgeS002G017082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (747621864887 : Int) * 274877906944 = (747621864887 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G017082F01LogPositive.hi = q11EdgeS002G017082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G017082F01AtanMagnitude : Rat := ((1223117716911582044989 : Rat) / 53615538137500000000)
def q11EdgeS002G017082F01AtanReduced : Rat := ((53615538137500000000 : Rat) / 1223117716911582044989)
def q11EdgeS002G017082F01AtanRatio : Rat := ((53615538137500000000 : Rat) / 1223117716911582044989)
def q11EdgeS002G017082F01AtanDown : Rat := ((48197247735 : Rat) / 1099511627776)
def q11EdgeS002G017082F01AtanUp : Rat := ((6024655967 : Rat) / 137438953472)
def q11EdgeS002G017082F01AtanIndex : Nat := 0
theorem q11EdgeS002G017082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G017082F01AtanArgument = q11EdgeS002G017082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G017082F01AtanArgument = N3.frac (1223117716911582044989) (53615538137500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt5 : (0 : Int) * 53615538137500000000 ≤ (1223117716911582044989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1223117716911582044989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G017082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G017082F01AtanMagnitude = N3.frac (1223117716911582044989) (53615538137500000000) := rfl
  have hInt8 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1223117716911582044989 : Int) * 53615538137500000000 = (1223117716911582044989 : Int) * 53615538137500000000 := rfl
  have hBridge11 : q11EdgeS002G017082F01AtanArgument = q11EdgeS002G017082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G017082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G017082F01AtanMagnitude = q11EdgeS002G017082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G017082F01AtanMagnitude = N3.frac (1223117716911582044989) (53615538137500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt5 : (1 : Int) * 53615538137500000000 < (1223117716911582044989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1169502178774082044988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G017082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (53615538137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1223117716911582044989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1223117716911582044989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 53615538137500000000 * (1223117716911582044989 : Int) = (53615538137500000000 : Int) * 1 * (1223117716911582044989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G017082F01AtanMagnitude) = N3.frac (53615538137500000000) (1223117716911582044989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G017082F01AtanReduced = N3.frac (53615538137500000000) (1223117716911582044989) := rfl
  have hInt14 : (1223117716911582044989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1223117716911582044989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (53615538137500000000 : Int) * 1223117716911582044989 = (53615538137500000000 : Int) * 1223117716911582044989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G017082F01AtanMagnitude) = q11EdgeS002G017082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G017082F01AtanIndex_exact : atIdx q11EdgeS002G017082F01AtanReduced = q11EdgeS002G017082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G017082F01AtanReduced = N3.frac (53615538137500000000) (1223117716911582044989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1223117716911582044989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1223117716911582044988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (53615538137500000000 : Int) * 8 < (1 : Int) * 1223117716911582044989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794193411811582044988 rfl
  have hBridge13 : q11EdgeS002G017082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G017082F01AtanIndex]
theorem q11EdgeS002G017082F01AtanRatio_exact : (q11EdgeS002G017082F01AtanReduced - (q11EdgeS002G017082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G017082F01AtanReduced * ((q11EdgeS002G017082F01AtanIndex : Rat) / 4)) = q11EdgeS002G017082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G017082F01AtanReduced = N3.frac (53615538137500000000) (1223117716911582044989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G017082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G017082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G017082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G017082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1223117716911582044989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1223117716911582044989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((53615538137500000000 : Int) * 1 - (0 : Int) * 1223117716911582044989) * (1223117716911582044989 : Int) = (53615538137500000000 : Int) * 1223117716911582044989 * 1 := rfl
  have hBridge16 : (q11EdgeS002G017082F01AtanReduced - ((q11EdgeS002G017082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (53615538137500000000) (1223117716911582044989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1223117716911582044989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53615538137500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1223117716911582044989 * 1 := rfl
  have hBridge22 : (q11EdgeS002G017082F01AtanReduced * ((q11EdgeS002G017082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G017082F01AtanReduced * ((q11EdgeS002G017082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1223117716911582044989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1223117716911582044989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (53615538137500000000 : Int) * 1 * (1223117716911582044989 : Int) = (53615538137500000000 : Int) * 1223117716911582044989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082F01AtanReduced - ((q11EdgeS002G017082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082F01AtanReduced * ((q11EdgeS002G017082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (53615538137500000000) (1223117716911582044989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G017082F01AtanRatio = N3.frac (53615538137500000000) (1223117716911582044989) := rfl
  have hInt35 : (1223117716911582044989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1223117716911582044989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (53615538137500000000 : Int) * 1223117716911582044989 = (53615538137500000000 : Int) * 1223117716911582044989 := rfl
  have hBridge38 : ((q11EdgeS002G017082F01AtanReduced - ((q11EdgeS002G017082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082F01AtanReduced * ((q11EdgeS002G017082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G017082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G017082F01AtanDown_exact : rdn q11EdgeS002G017082F01AtanRatio = q11EdgeS002G017082F01AtanDown := by
  have hBridge1 : q11EdgeS002G017082F01AtanRatio = N3.frac (53615538137500000000) (1223117716911582044989) := rfl
  have hInt2 : 0 < (1223117716911582044989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (48197247735 : Int) * 1223117716911582044989 ≤ (53615538137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 593713394087251650085 rfl
  have hInt4 : (53615538137500000000 : Int) * 1099511627776 < ((48197247735 : Int)+1) * 1223117716911582044989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 629404322824330394903 rfl
  have hBridge5 : (rdn q11EdgeS002G017082F01AtanRatio) = N3.frac (48197247735) 1099511627776 := root129_rdn_cert (48197247735 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082F01AtanDown = N3.frac (48197247735) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48197247735 : Int) * 1099511627776 = (48197247735 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G017082F01AtanRatio) = q11EdgeS002G017082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G017082F01AtanUp_exact : rup q11EdgeS002G017082F01AtanRatio = q11EdgeS002G017082F01AtanUp := by
  have hBridge1 : q11EdgeS002G017082F01AtanRatio = N3.frac (53615538137500000000) (1223117716911582044989) := rfl
  have hInt2 : 0 < (1223117716911582044989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((48197247736 : Int)-1) * 1223117716911582044989 < (53615538137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 593713394087251650084 rfl
  have hInt4 : (53615538137500000000 : Int) * 1099511627776 ≤ (48197247736 : Int) * 1223117716911582044989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 629404322824330394904 rfl
  have hBridge5 : (rup q11EdgeS002G017082F01AtanRatio) = N3.frac (48197247736) 1099511627776 := root129_rup_cert (48197247736 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082F01AtanUp = N3.frac (6024655967) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48197247736 : Int) * 137438953472 = (6024655967 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G017082F01AtanRatio) = q11EdgeS002G017082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G017082F01AtanH0 : Rat := ((28386576178282986153624626068084053151375626036171987847108980101160456301807355028389151905549999155982170652688946803311 : Rat) / (11 * 2 ^ 400))
def q11EdgeS002G017082F01AtanH1 : Rat := ((23468805868530717448362074350629791813437984829271400028752028748020257058962214888360468900838851 : Rat) / (33 * 2 ^ 320))
def q11EdgeS002G017082F01AtanH2 : Rat := ((19408682270427111699265288822089598866707640846432043843968821353077710411 : Rat) / (55 * 2 ^ 240))
def q11EdgeS002G017082F01AtanH3 : Rat := ((16052529182545418301791058551049841748111908798311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G017082F01AtanH4 : Rat := ((13277277243557860258095911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G017082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082F01AtanP1 : Rat := ((2322974689228962630225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G017082F01AtanP2 : Rat := ((5396211406798395510531506636089550083550625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G017082F01AtanP3 : Rat := ((12535262515721286053726630935072684228617042420897244606942640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G017082F01AtanP4 : Rat := ((29119097546861118757496053855299107920388972000318617138718542476358923918206937890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G017082F01AtanP5 : Rat := ((67642926574547555435994129066743076649110544295018236483001606185668922312636947085580248655905713369140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G017082F01AtanP6 : Rat := ((157132806338047145289263679206612571150650348164229841771997853705143842321333359079777779666223844429568278669244008847900390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G017082F01AtanH6_exact : hsum (-q11EdgeS002G017082F01AtanDown ^ 2) 6 0 = q11EdgeS002G017082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G017082F01AtanDown = N3.frac (48197247735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48197247735 : Int) * (48197247735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2322974689228962630225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F01AtanDown ^ 2) = (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) := pow_two q11EdgeS002G017082F01AtanDown
  have hBridge8 : (q11EdgeS002G017082F01AtanDown ^ 2) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F01AtanDown ^ 2)) = N3.frac (-2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G017082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G017082F01AtanH5_exact : hsum (-q11EdgeS002G017082F01AtanDown ^ 2) 5 1 = q11EdgeS002G017082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G017082F01AtanDown = N3.frac (48197247735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48197247735 : Int) * (48197247735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2322974689228962630225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F01AtanDown ^ 2) = (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) := pow_two q11EdgeS002G017082F01AtanDown
  have hBridge8 : (q11EdgeS002G017082F01AtanDown ^ 2) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F01AtanDown ^ 2)) = N3.frac (-2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2322974689228962630225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F01AtanDown ^ 2)) * q11EdgeS002G017082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082F01AtanDown ^ 2)) * q11EdgeS002G017082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082F01AtanDown ^ 2)) * q11EdgeS002G017082F01AtanH6)) = q11EdgeS002G017082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F01AtanDown ^ 2) 5 0 q11EdgeS002G017082F01AtanH6 q11EdgeS002G017082F01AtanH5 q11EdgeS002G017082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f29b2e8790887b93 : q11EdgeS002G017082F01AtanH4 = N3.frac (13277277243557860258095911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G017082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F01AtanH4_exact : hsum (-q11EdgeS002G017082F01AtanDown ^ 2) 4 2 = q11EdgeS002G017082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G017082F01AtanDown = N3.frac (48197247735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48197247735 : Int) * (48197247735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2322974689228962630225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F01AtanDown ^ 2) = (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) := pow_two q11EdgeS002G017082F01AtanDown
  have hBridge8 : (q11EdgeS002G017082F01AtanDown ^ 2) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F01AtanDown ^ 2)) = N3.frac (-2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F01AtanH4 = N3.frac (13277277243557860258095911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f29b2e8790887b93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2322974689228962630225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2322974689228962630225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F01AtanDown ^ 2)) * q11EdgeS002G017082F01AtanH5) = N3.frac (-2322974689228962630225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2322974689228962630225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13277277243557860258095911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082F01AtanDown ^ 2)) * q11EdgeS002G017082F01AtanH5)) = N3.frac (13277277243557860258095911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13277277243557860258095911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13277277243557860258095911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082F01AtanDown ^ 2)) * q11EdgeS002G017082F01AtanH5)) = q11EdgeS002G017082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F01AtanDown ^ 2) 4 1 q11EdgeS002G017082F01AtanH5 q11EdgeS002G017082F01AtanH4 q11EdgeS002G017082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5eb3a42ec71d11ff : q11EdgeS002G017082F01AtanH3 = N3.frac (16052529182545418301791058551049841748111908798311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G017082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F01AtanH3_exact : hsum (-q11EdgeS002G017082F01AtanDown ^ 2) 3 3 = q11EdgeS002G017082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G017082F01AtanDown = N3.frac (48197247735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48197247735 : Int) * (48197247735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2322974689228962630225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F01AtanDown ^ 2) = (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) := pow_two q11EdgeS002G017082F01AtanDown
  have hBridge8 : (q11EdgeS002G017082F01AtanDown ^ 2) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F01AtanDown ^ 2)) = N3.frac (-2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F01AtanH3 = N3.frac (16052529182545418301791058551049841748111908798311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5eb3a42ec71d11ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F01AtanH4 = N3.frac (13277277243557860258095911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f29b2e8790887b93
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2322974689228962630225 : Int) * (13277277243557860258095911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-3426975442073399778496372689895924014764167775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F01AtanDown ^ 2)) * q11EdgeS002G017082F01AtanH4) = N3.frac (-3426975442073399778496372689895924014764167775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-3426975442073399778496372689895924014764167775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16052529182545418301791058551049841748111908798311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082F01AtanDown ^ 2)) * q11EdgeS002G017082F01AtanH4)) = N3.frac (16052529182545418301791058551049841748111908798311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16052529182545418301791058551049841748111908798311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16052529182545418301791058551049841748111908798311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082F01AtanDown ^ 2)) * q11EdgeS002G017082F01AtanH4)) = q11EdgeS002G017082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F01AtanDown ^ 2) 3 2 q11EdgeS002G017082F01AtanH4 q11EdgeS002G017082F01AtanH3 q11EdgeS002G017082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e656d084b10cc175 : q11EdgeS002G017082F01AtanH2 = N3.frac (19408682270427111699265288822089598866707640846432043843968821353077710411) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G017082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F01AtanH2_exact : hsum (-q11EdgeS002G017082F01AtanDown ^ 2) 2 4 = q11EdgeS002G017082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G017082F01AtanDown = N3.frac (48197247735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48197247735 : Int) * (48197247735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2322974689228962630225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F01AtanDown ^ 2) = (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) := pow_two q11EdgeS002G017082F01AtanDown
  have hBridge8 : (q11EdgeS002G017082F01AtanDown ^ 2) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F01AtanDown ^ 2)) = N3.frac (-2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F01AtanH2 = N3.frac (19408682270427111699265288822089598866707640846432043843968821353077710411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e656d084b10cc175
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F01AtanH3 = N3.frac (16052529182545418301791058551049841748111908798311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5eb3a42ec71d11ff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2322974689228962630225 : Int) * (16052529182545418301791058551049841748111908798311 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-5327088427023185230196737216500961478936403839952939073769372228221425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F01AtanDown ^ 2)) * q11EdgeS002G017082F01AtanH3) = N3.frac (-5327088427023185230196737216500961478936403839952939073769372228221425) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-5327088427023185230196737216500961478936403839952939073769372228221425 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19408682270427111699265288822089598866707640846432043843968821353077710411 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082F01AtanDown ^ 2)) * q11EdgeS002G017082F01AtanH3)) = N3.frac (19408682270427111699265288822089598866707640846432043843968821353077710411) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19408682270427111699265288822089598866707640846432043843968821353077710411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19408682270427111699265288822089598866707640846432043843968821353077710411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082F01AtanDown ^ 2)) * q11EdgeS002G017082F01AtanH3)) = q11EdgeS002G017082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F01AtanDown ^ 2) 2 3 q11EdgeS002G017082F01AtanH3 q11EdgeS002G017082F01AtanH2 q11EdgeS002G017082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_da4f13387488dc27 : q11EdgeS002G017082F01AtanH1 = N3.frac (23468805868530717448362074350629791813437984829271400028752028748020257058962214888360468900838851) (((33 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G017082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F01AtanH1_exact : hsum (-q11EdgeS002G017082F01AtanDown ^ 2) 1 5 = q11EdgeS002G017082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G017082F01AtanDown = N3.frac (48197247735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48197247735 : Int) * (48197247735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2322974689228962630225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F01AtanDown ^ 2) = (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) := pow_two q11EdgeS002G017082F01AtanDown
  have hBridge8 : (q11EdgeS002G017082F01AtanDown ^ 2) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F01AtanDown ^ 2)) = N3.frac (-2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F01AtanH1 = N3.frac (23468805868530717448362074350629791813437984829271400028752028748020257058962214888360468900838851) (((33 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_da4f13387488dc27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F01AtanH2 = N3.frac (19408682270427111699265288822089598866707640846432043843968821353077710411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e656d084b10cc175
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2322974689228962630225 : Int) * (19408682270427111699265288822089598866707640846432043843968821353077710411 : Int) * (((11 * 2 ^ 320 : Nat) : Int) : Int) = (-9017175533097819327721472411760482397254972217260146888476312674719974874943720630704685154495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F01AtanDown ^ 2)) * q11EdgeS002G017082F01AtanH2) = N3.frac (-9017175533097819327721472411760482397254972217260146888476312674719974874943720630704685154495) (((11 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 320 : Nat) : Int) + (-9017175533097819327721472411760482397254972217260146888476312674719974874943720630704685154495 : Int) * 3) * (((33 * 2 ^ 320 : Nat) : Int) : Int) = (23468805868530717448362074350629791813437984829271400028752028748020257058962214888360468900838851 : Int) * 3 * ((11 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082F01AtanDown ^ 2)) * q11EdgeS002G017082F01AtanH2)) = N3.frac (23468805868530717448362074350629791813437984829271400028752028748020257058962214888360468900838851) (((33 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (23468805868530717448362074350629791813437984829271400028752028748020257058962214888360468900838851 : Int) * ((33 * 2 ^ 320 : Nat) : Int) = (23468805868530717448362074350629791813437984829271400028752028748020257058962214888360468900838851 : Int) * ((33 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082F01AtanDown ^ 2)) * q11EdgeS002G017082F01AtanH2)) = q11EdgeS002G017082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F01AtanDown ^ 2) 1 4 q11EdgeS002G017082F01AtanH2 q11EdgeS002G017082F01AtanH1 q11EdgeS002G017082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b05d14c51c56ca51 : q11EdgeS002G017082F01AtanH0 = N3.frac (28386576178282986153624626068084053151375626036171987847108980101160456301807355028389151905549999155982170652688946803311) (((11 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G017082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F01AtanH0_exact : hsum (-q11EdgeS002G017082F01AtanDown ^ 2) 0 6 = q11EdgeS002G017082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G017082F01AtanDown = N3.frac (48197247735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48197247735 : Int) * (48197247735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2322974689228962630225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082F01AtanDown ^ 2) = (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) := pow_two q11EdgeS002G017082F01AtanDown
  have hBridge8 : (q11EdgeS002G017082F01AtanDown ^ 2) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082F01AtanDown ^ 2)) = N3.frac (-2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082F01AtanH0 = N3.frac (28386576178282986153624626068084053151375626036171987847108980101160456301807355028389151905549999155982170652688946803311) (((11 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b05d14c51c56ca51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082F01AtanH1 = N3.frac (23468805868530717448362074350629791813437984829271400028752028748020257058962214888360468900838851) (((33 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_da4f13387488dc27
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2322974689228962630225 : Int) * (23468805868530717448362074350629791813437984829271400028752028748020257058962214888360468900838851 : Int) * (((11 * 2 ^ 400 : Nat) : Int) : Int) = (-18172480673008332590484823949077466251137684949470794028272820786667540377898112536946980531516989812764239011275623825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((33 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082F01AtanDown ^ 2)) * q11EdgeS002G017082F01AtanH1) = N3.frac (-18172480673008332590484823949077466251137684949470794028272820786667540377898112536946980531516989812764239011275623825) (((11 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 400 : Nat) : Int) + (-18172480673008332590484823949077466251137684949470794028272820786667540377898112536946980531516989812764239011275623825 : Int) * 1) * (((11 * 2 ^ 400 : Nat) : Int) : Int) = (28386576178282986153624626068084053151375626036171987847108980101160456301807355028389151905549999155982170652688946803311 : Int) * 1 * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082F01AtanDown ^ 2)) * q11EdgeS002G017082F01AtanH1)) = N3.frac (28386576178282986153624626068084053151375626036171987847108980101160456301807355028389151905549999155982170652688946803311) (((11 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (28386576178282986153624626068084053151375626036171987847108980101160456301807355028389151905549999155982170652688946803311 : Int) * ((11 * 2 ^ 400 : Nat) : Int) = (28386576178282986153624626068084053151375626036171987847108980101160456301807355028389151905549999155982170652688946803311 : Int) * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082F01AtanDown ^ 2)) * q11EdgeS002G017082F01AtanH1)) = q11EdgeS002G017082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082F01AtanDown ^ 2) 0 5 q11EdgeS002G017082F01AtanH1 q11EdgeS002G017082F01AtanH0 q11EdgeS002G017082F01AtanH1_exact hBridge33
theorem q11EdgeS002G017082F01AtanP0_exact : (q11EdgeS002G017082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G017082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G017082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a00bbaee209ada51 : q11EdgeS002G017082F01AtanP1 = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G017082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F01AtanP1_exact : (q11EdgeS002G017082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G017082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G017082F01AtanP1 = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a00bbaee209ada51
  have hBridge2 : q11EdgeS002G017082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082F01AtanDown = N3.frac (48197247735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48197247735 : Int) * (48197247735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2322974689228962630225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F01AtanDown ^ 2) = (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) := pow_two q11EdgeS002G017082F01AtanDown
  have hBridge10 : (q11EdgeS002G017082F01AtanDown ^ 2) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2322974689228962630225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2322974689228962630225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F01AtanP0 * (q11EdgeS002G017082F01AtanDown ^ 2)) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2322974689228962630225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2322974689228962630225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F01AtanP0 * (q11EdgeS002G017082F01AtanDown ^ 2)) = q11EdgeS002G017082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F01AtanDown ^ 2) 0 q11EdgeS002G017082F01AtanP0 q11EdgeS002G017082F01AtanP1 q11EdgeS002G017082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c9b11f7073b279a0 : q11EdgeS002G017082F01AtanP2 = N3.frac (5396211406798395510531506636089550083550625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G017082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F01AtanP2_exact : (q11EdgeS002G017082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G017082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G017082F01AtanP2 = N3.frac (5396211406798395510531506636089550083550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c9b11f7073b279a0
  have hBridge2 : q11EdgeS002G017082F01AtanP1 = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a00bbaee209ada51
  have hBridge3 : q11EdgeS002G017082F01AtanDown = N3.frac (48197247735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48197247735 : Int) * (48197247735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2322974689228962630225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F01AtanDown ^ 2) = (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) := pow_two q11EdgeS002G017082F01AtanDown
  have hBridge10 : (q11EdgeS002G017082F01AtanDown ^ 2) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2322974689228962630225 : Int) * (2322974689228962630225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5396211406798395510531506636089550083550625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F01AtanP1 * (q11EdgeS002G017082F01AtanDown ^ 2)) = N3.frac (5396211406798395510531506636089550083550625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5396211406798395510531506636089550083550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5396211406798395510531506636089550083550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F01AtanP1 * (q11EdgeS002G017082F01AtanDown ^ 2)) = q11EdgeS002G017082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F01AtanDown ^ 2) 1 q11EdgeS002G017082F01AtanP1 q11EdgeS002G017082F01AtanP2 q11EdgeS002G017082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_716971790dd017b0 : q11EdgeS002G017082F01AtanP3 = N3.frac (12535262515721286053726630935072684228617042420897244606942640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G017082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F01AtanP3_exact : (q11EdgeS002G017082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G017082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G017082F01AtanP3 = N3.frac (12535262515721286053726630935072684228617042420897244606942640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_716971790dd017b0
  have hBridge2 : q11EdgeS002G017082F01AtanP2 = N3.frac (5396211406798395510531506636089550083550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c9b11f7073b279a0
  have hBridge3 : q11EdgeS002G017082F01AtanDown = N3.frac (48197247735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48197247735 : Int) * (48197247735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2322974689228962630225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F01AtanDown ^ 2) = (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) := pow_two q11EdgeS002G017082F01AtanDown
  have hBridge10 : (q11EdgeS002G017082F01AtanDown ^ 2) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5396211406798395510531506636089550083550625 : Int) * (2322974689228962630225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (12535262515721286053726630935072684228617042420897244606942640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F01AtanP2 * (q11EdgeS002G017082F01AtanDown ^ 2)) = N3.frac (12535262515721286053726630935072684228617042420897244606942640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12535262515721286053726630935072684228617042420897244606942640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (12535262515721286053726630935072684228617042420897244606942640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F01AtanP2 * (q11EdgeS002G017082F01AtanDown ^ 2)) = q11EdgeS002G017082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F01AtanDown ^ 2) 2 q11EdgeS002G017082F01AtanP2 q11EdgeS002G017082F01AtanP3 q11EdgeS002G017082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0a87680e78efd3b3 : q11EdgeS002G017082F01AtanP4 = N3.frac (29119097546861118757496053855299107920388972000318617138718542476358923918206937890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G017082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F01AtanP4_exact : (q11EdgeS002G017082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G017082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G017082F01AtanP4 = N3.frac (29119097546861118757496053855299107920388972000318617138718542476358923918206937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0a87680e78efd3b3
  have hBridge2 : q11EdgeS002G017082F01AtanP3 = N3.frac (12535262515721286053726630935072684228617042420897244606942640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_716971790dd017b0
  have hBridge3 : q11EdgeS002G017082F01AtanDown = N3.frac (48197247735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48197247735 : Int) * (48197247735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2322974689228962630225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F01AtanDown ^ 2) = (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) := pow_two q11EdgeS002G017082F01AtanDown
  have hBridge10 : (q11EdgeS002G017082F01AtanDown ^ 2) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12535262515721286053726630935072684228617042420897244606942640625 : Int) * (2322974689228962630225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (29119097546861118757496053855299107920388972000318617138718542476358923918206937890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F01AtanP3 * (q11EdgeS002G017082F01AtanDown ^ 2)) = N3.frac (29119097546861118757496053855299107920388972000318617138718542476358923918206937890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29119097546861118757496053855299107920388972000318617138718542476358923918206937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (29119097546861118757496053855299107920388972000318617138718542476358923918206937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F01AtanP3 * (q11EdgeS002G017082F01AtanDown ^ 2)) = q11EdgeS002G017082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F01AtanDown ^ 2) 3 q11EdgeS002G017082F01AtanP3 q11EdgeS002G017082F01AtanP4 q11EdgeS002G017082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3902dfe41569c047 : q11EdgeS002G017082F01AtanP5 = N3.frac (67642926574547555435994129066743076649110544295018236483001606185668922312636947085580248655905713369140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G017082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F01AtanP5_exact : (q11EdgeS002G017082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G017082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G017082F01AtanP5 = N3.frac (67642926574547555435994129066743076649110544295018236483001606185668922312636947085580248655905713369140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3902dfe41569c047
  have hBridge2 : q11EdgeS002G017082F01AtanP4 = N3.frac (29119097546861118757496053855299107920388972000318617138718542476358923918206937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0a87680e78efd3b3
  have hBridge3 : q11EdgeS002G017082F01AtanDown = N3.frac (48197247735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48197247735 : Int) * (48197247735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2322974689228962630225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F01AtanDown ^ 2) = (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) := pow_two q11EdgeS002G017082F01AtanDown
  have hBridge10 : (q11EdgeS002G017082F01AtanDown ^ 2) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29119097546861118757496053855299107920388972000318617138718542476358923918206937890625 : Int) * (2322974689228962630225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (67642926574547555435994129066743076649110544295018236483001606185668922312636947085580248655905713369140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F01AtanP4 * (q11EdgeS002G017082F01AtanDown ^ 2)) = N3.frac (67642926574547555435994129066743076649110544295018236483001606185668922312636947085580248655905713369140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67642926574547555435994129066743076649110544295018236483001606185668922312636947085580248655905713369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (67642926574547555435994129066743076649110544295018236483001606185668922312636947085580248655905713369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F01AtanP4 * (q11EdgeS002G017082F01AtanDown ^ 2)) = q11EdgeS002G017082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F01AtanDown ^ 2) 4 q11EdgeS002G017082F01AtanP4 q11EdgeS002G017082F01AtanP5 q11EdgeS002G017082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0f5a111eb518fbb4 : q11EdgeS002G017082F01AtanP6 = N3.frac (157132806338047145289263679206612571150650348164229841771997853705143842321333359079777779666223844429568278669244008847900390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G017082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F01AtanP6_exact : (q11EdgeS002G017082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G017082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G017082F01AtanP6 = N3.frac (157132806338047145289263679206612571150650348164229841771997853705143842321333359079777779666223844429568278669244008847900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0f5a111eb518fbb4
  have hBridge2 : q11EdgeS002G017082F01AtanP5 = N3.frac (67642926574547555435994129066743076649110544295018236483001606185668922312636947085580248655905713369140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3902dfe41569c047
  have hBridge3 : q11EdgeS002G017082F01AtanDown = N3.frac (48197247735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48197247735 : Int) * (48197247735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2322974689228962630225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082F01AtanDown ^ 2) = (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanDown) := pow_two q11EdgeS002G017082F01AtanDown
  have hBridge10 : (q11EdgeS002G017082F01AtanDown ^ 2) = N3.frac (2322974689228962630225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67642926574547555435994129066743076649110544295018236483001606185668922312636947085580248655905713369140625 : Int) * (2322974689228962630225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (157132806338047145289263679206612571150650348164229841771997853705143842321333359079777779666223844429568278669244008847900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082F01AtanP5 * (q11EdgeS002G017082F01AtanDown ^ 2)) = N3.frac (157132806338047145289263679206612571150650348164229841771997853705143842321333359079777779666223844429568278669244008847900390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (157132806338047145289263679206612571150650348164229841771997853705143842321333359079777779666223844429568278669244008847900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (157132806338047145289263679206612571150650348164229841771997853705143842321333359079777779666223844429568278669244008847900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082F01AtanP5 * (q11EdgeS002G017082F01AtanDown ^ 2)) = q11EdgeS002G017082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082F01AtanDown ^ 2) 5 q11EdgeS002G017082F01AtanP5 q11EdgeS002G017082F01AtanP6 q11EdgeS002G017082F01AtanP5_exact hBridge19
def q11EdgeS002G017082F01AtanSeries : QI := ⟨((1653997716641898388454932577489677426634591176848062987037964938178767744090950786212038800624062803597406489705144205555236861514865928516721371986525472335 : Rat) / (11 * 2 ^ 520)), ((1653997716676237635324878759431336625974312561141361837537325344713490723418083929195388458427216203648854751931532865073883557029756750968371647297257945521 : Rat) / (11 * 2 ^ 520))⟩
def q11EdgeS002G017082F01AtanShifted : QI := ⟨((1653997716641898388454932577489677426634591176848062987037964938178767744090950786212038800624062803597406489705144205555236861514865928516721371986525472335 : Rat) / (11 * 2 ^ 520)), ((1653997716676237635324878759431336625974312561141361837537325344713490723418083929195388458427216203648854751931532865073883557029756750968371647297257945521 : Rat) / (11 * 2 ^ 520))⟩
def q11EdgeS002G017082F01AtanPositive : QI := ⟨((5498275423174119774017938956223525279965419547697935034478762679586280513904714142115901536321910640189828189989949809314635837640219387327399400619772564064591642571439903 : Rat) / (1049041748046875 * 2 ^ 520)), ((5498275423177394619814402743073047962775413640283311503516225856055002273518273949713152674565260568233653211003646352033572981354948367014868037130690674043348145273962721 : Rat) / (1049041748046875 * 2 ^ 520))⟩
def q11EdgeS002G017082F01AtanValue : QI := ⟨((104933900847 : Rat) / 68719476736), ((839471206777 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_73116a7559768661 : q11EdgeS002G017082F01AtanSeries.lo = N3.frac (1653997716641898388454932577489677426634591176848062987037964938178767744090950786212038800624062803597406489705144205555236861514865928516721371986525472335) (((11 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ee50b9e11792784 : q11EdgeS002G017082F01AtanSeries.hi = N3.frac (1653997716676237635324878759431336625974312561141361837537325344713490723418083929195388458427216203648854751931532865073883557029756750968371647297257945521) (((11 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F01AtanSeries_exact : atser q11EdgeS002G017082F01AtanRatio = q11EdgeS002G017082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G017082F01AtanRatio q11EdgeS002G017082F01AtanDown q11EdgeS002G017082F01AtanUp q11EdgeS002G017082F01AtanH0 q11EdgeS002G017082F01AtanP6 q11EdgeS002G017082F01AtanSeries
    q11EdgeS002G017082F01AtanDown_exact q11EdgeS002G017082F01AtanUp_exact q11EdgeS002G017082F01AtanH0_exact q11EdgeS002G017082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F01AtanDown = N3.frac (48197247735) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G017082F01AtanUp = N3.frac (6024655967) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G017082F01AtanH0 = N3.frac (28386576178282986153624626068084053151375626036171987847108980101160456301807355028389151905549999155982170652688946803311) (((11 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b05d14c51c56ca51
  have hBridge7 : q11EdgeS002G017082F01AtanP6 = N3.frac (157132806338047145289263679206612571150650348164229841771997853705143842321333359079777779666223844429568278669244008847900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0f5a111eb518fbb4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (48197247735 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48197247735 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G017082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (48197247735 : Int) * (28386576178282986153624626068084053151375626036171987847108980101160456301807355028389151905549999155982170652688946803311 : Int) * (((11 * 2 ^ 440 : Nat) : Int) : Int) = (1368154844413154610581820870800186086539758504106097369334520817478815873363851018548369912378340630749913586190695812975416585250585 : Int) * 1099511627776 * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanH0) = N3.frac (1368154844413154610581820870800186086539758504106097369334520817478815873363851018548369912378340630749913586190695812975416585250585) (((11 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (48197247735 : Int) * (157132806338047145289263679206612571150650348164229841771997853705143842321333359079777779666223844429568278669244008847900390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7573368794370636417616179782458674341913208836835388149364831940915105412171081383087761275321236241936002086119069619606787061556396484375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanP6) = N3.frac (7573368794370636417616179782458674341913208836835388149364831940915105412171081383087761275321236241936002086119069619606787061556396484375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7573368794370636417616179782458674341913208836835388149364831940915105412171081383087761275321236241936002086119069619606787061556396484375 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (582566830336202801355090752496821103224092987448876011489602456993469647090083183314443175024710480148923237393774586123599004735107421875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanP6) / (13 : Rat)) = N3.frac (582566830336202801355090752496821103224092987448876011489602456993469647090083183314443175024710480148923237393774586123599004735107421875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((11 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : ((1368154844413154610581820870800186086539758504106097369334520817478815873363851018548369912378340630749913586190695812975416585250585 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (582566830336202801355090752496821103224092987448876011489602456993469647090083183314443175024710480148923237393774586123599004735107421875 : Int) * ((11 * 2 ^ 440 : Nat) : Int)) * (((11 * 2 ^ 520 : Nat) : Int) : Int) = (1653997716641898388454932577489677426634591176848062987037964938178767744090950786212038800624062803597406489705144205555236861514865928516721371986525472335 : Int) * ((11 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanH0) - ((q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanP6) / (13 : Rat))) = N3.frac (1653997716641898388454932577489677426634591176848062987037964938178767744090950786212038800624062803597406489705144205555236861514865928516721371986525472335) (((11 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((11 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt37 : ((1368154844413154610581820870800186086539758504106097369334520817478815873363851018548369912378340630749913586190695812975416585250585 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (582566830336202801355090752496821103224092987448876011489602456993469647090083183314443175024710480148923237393774586123599004735107421875 : Int) * ((11 * 2 ^ 440 : Nat) : Int)) * (((11 * 2 ^ 520 : Nat) : Int) : Int) = (1653997716641898401271402844886139056446587731778127257968010662054039996862204840068371036605892836515156340248774768831548084177906823235899476158888753585 : Int) * ((11 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanH0) + ((q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanP6) / (13 : Rat))) = N3.frac (1653997716641898401271402844886139056446587731778127257968010662054039996862204840068371036605892836515156340248774768831548084177906823235899476158888753585) (((11 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6024655967 : Int) * 1099511627776 - (48197247735 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G017082F01AtanUp - q11EdgeS002G017082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((11 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((11 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt47 : ((1653997716641898401271402844886139056446587731778127257968010662054039996862204840068371036605892836515156340248774768831548084177906823235899476158888753585 : Int) * 1099511627776 + (1 : Int) * ((11 * 2 ^ 520 : Nat) : Int)) * (((11 * 2 ^ 520 : Nat) : Int) : Int) = (1653997716676237635324878759431336625974312561141361837537325344713490723418083929195388458427216203648854751931532865073883557029756750968371647297257945521 : Int) * ((11 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanH0) + ((q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G017082F01AtanUp - q11EdgeS002G017082F01AtanDown)) = N3.frac (1653997716676237635324878759431336625974312561141361837537325344713490723418083929195388458427216203648854751931532865073883557029756750968371647297257945521) (((11 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G017082F01AtanSeries.lo = N3.frac (1653997716641898388454932577489677426634591176848062987037964938178767744090950786212038800624062803597406489705144205555236861514865928516721371986525472335) (((11 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73116a7559768661
  have hBridge52 : q11EdgeS002G017082F01AtanSeries.hi = N3.frac (1653997716676237635324878759431336625974312561141361837537325344713490723418083929195388458427216203648854751931532865073883557029756750968371647297257945521) (((11 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ee50b9e11792784
  have hInt53 : (((11 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt54 : (((11 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt55 : (1653997716641898388454932577489677426634591176848062987037964938178767744090950786212038800624062803597406489705144205555236861514865928516721371986525472335 : Int) * ((11 * 2 ^ 520 : Nat) : Int) = (1653997716641898388454932577489677426634591176848062987037964938178767744090950786212038800624062803597406489705144205555236861514865928516721371986525472335 : Int) * ((11 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanH0) - ((q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanP6) / (13 : Rat))) = q11EdgeS002G017082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((11 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt58 : (((11 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt59 : (1653997716676237635324878759431336625974312561141361837537325344713490723418083929195388458427216203648854751931532865073883557029756750968371647297257945521 : Int) * ((11 * 2 ^ 520 : Nat) : Int) = (1653997716676237635324878759431336625974312561141361837537325344713490723418083929195388458427216203648854751931532865073883557029756750968371647297257945521 : Int) * ((11 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanH0) + ((q11EdgeS002G017082F01AtanDown * q11EdgeS002G017082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G017082F01AtanUp - q11EdgeS002G017082F01AtanDown)) = q11EdgeS002G017082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2ccbc34b8854fbbb : q11EdgeS002G017082F01AtanShifted.lo = N3.frac (1653997716641898388454932577489677426634591176848062987037964938178767744090950786212038800624062803597406489705144205555236861514865928516721371986525472335) (((11 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b74223d58bf6e4a : q11EdgeS002G017082F01AtanShifted.hi = N3.frac (1653997716676237635324878759431336625974312561141361837537325344713490723418083929195388458427216203648854751931532865073883557029756750968371647297257945521) (((11 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F01AtanShifted_exact : atanS q11EdgeS002G017082F01AtanReduced = q11EdgeS002G017082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G017082F01AtanReduced q11EdgeS002G017082F01AtanRatio q11EdgeS002G017082F01AtanIndex q11EdgeS002G017082F01AtanSeries q11EdgeS002G017082F01AtanShifted
    q11EdgeS002G017082F01AtanIndex_exact q11EdgeS002G017082F01AtanRatio_exact q11EdgeS002G017082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F01AtanSeries.lo = N3.frac (1653997716641898388454932577489677426634591176848062987037964938178767744090950786212038800624062803597406489705144205555236861514865928516721371986525472335) (((11 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73116a7559768661
  have hBridge5 : q11EdgeS002G017082F01AtanSeries.hi = N3.frac (1653997716676237635324878759431336625974312561141361837537325344713490723418083929195388458427216203648854751931532865073883557029756750968371647297257945521) (((11 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ee50b9e11792784
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((11 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt8 : (((11 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt9 : ((0 : Int) * ((11 * 2 ^ 520 : Nat) : Int) + (1653997716641898388454932577489677426634591176848062987037964938178767744090950786212038800624062803597406489705144205555236861514865928516721371986525472335 : Int) * 1) * (((11 * 2 ^ 520 : Nat) : Int) : Int) = (1653997716641898388454932577489677426634591176848062987037964938178767744090950786212038800624062803597406489705144205555236861514865928516721371986525472335 : Int) * 1 * ((11 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G017082F01AtanSeries.lo) = N3.frac (1653997716641898388454932577489677426634591176848062987037964938178767744090950786212038800624062803597406489705144205555236861514865928516721371986525472335) (((11 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((11 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt13 : (((11 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : ((0 : Int) * ((11 * 2 ^ 520 : Nat) : Int) + (1653997716676237635324878759431336625974312561141361837537325344713490723418083929195388458427216203648854751931532865073883557029756750968371647297257945521 : Int) * 1) * (((11 * 2 ^ 520 : Nat) : Int) : Int) = (1653997716676237635324878759431336625974312561141361837537325344713490723418083929195388458427216203648854751931532865073883557029756750968371647297257945521 : Int) * 1 * ((11 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G017082F01AtanSeries.hi) = N3.frac (1653997716676237635324878759431336625974312561141361837537325344713490723418083929195388458427216203648854751931532865073883557029756750968371647297257945521) (((11 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G017082F01AtanShifted.lo = N3.frac (1653997716641898388454932577489677426634591176848062987037964938178767744090950786212038800624062803597406489705144205555236861514865928516721371986525472335) (((11 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ccbc34b8854fbbb
  have hBridge17 : q11EdgeS002G017082F01AtanShifted.hi = N3.frac (1653997716676237635324878759431336625974312561141361837537325344713490723418083929195388458427216203648854751931532865073883557029756750968371647297257945521) (((11 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b74223d58bf6e4a
  have hInt18 : (((11 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((11 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt20 : (1653997716641898388454932577489677426634591176848062987037964938178767744090950786212038800624062803597406489705144205555236861514865928516721371986525472335 : Int) * ((11 * 2 ^ 520 : Nat) : Int) = (1653997716641898388454932577489677426634591176848062987037964938178767744090950786212038800624062803597406489705144205555236861514865928516721371986525472335 : Int) * ((11 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G017082F01AtanSeries.lo) = q11EdgeS002G017082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((11 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (((11 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt24 : (1653997716676237635324878759431336625974312561141361837537325344713490723418083929195388458427216203648854751931532865073883557029756750968371647297257945521 : Int) * ((11 * 2 ^ 520 : Nat) : Int) = (1653997716676237635324878759431336625974312561141361837537325344713490723418083929195388458427216203648854751931532865073883557029756750968371647297257945521 : Int) * ((11 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G017082F01AtanSeries.hi) = q11EdgeS002G017082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G017082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d30b5ae1fc226ff7 : q11EdgeS002G017082F01AtanPositive.lo = N3.frac (5498275423174119774017938956223525279965419547697935034478762679586280513904714142115901536321910640189828189989949809314635837640219387327399400619772564064591642571439903) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ffc9ba3734d95ba0 : q11EdgeS002G017082F01AtanPositive.hi = N3.frac (5498275423177394619814402743073047962775413640283311503516225856055002273518273949713152674565260568233653211003646352033572981354948367014868037130690674043348145273962721) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G017082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082F01AtanPositive_exact : atanP q11EdgeS002G017082F01AtanMagnitude = q11EdgeS002G017082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G017082F01AtanMagnitude q11EdgeS002G017082F01AtanReduced q11EdgeS002G017082F01AtanShifted q11EdgeS002G017082F01AtanPositive
    q11EdgeS002G017082F01AtanReduced_exact q11EdgeS002G017082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F01AtanMagnitude = N3.frac (1223117716911582044989) (53615538137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt7 : (1 : Int) * 53615538137500000000 < (1223117716911582044989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1169502178774082044988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G017082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G017082F01AtanShifted.lo = N3.frac (1653997716641898388454932577489677426634591176848062987037964938178767744090950786212038800624062803597406489705144205555236861514865928516721371986525472335) (((11 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ccbc34b8854fbbb
  have hBridge24 : q11EdgeS002G017082F01AtanShifted.hi = N3.frac (1653997716676237635324878759431336625974312561141361837537325344713490723418083929195388458427216203648854751931532865073883557029756750968371647297257945521) (((11 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b74223d58bf6e4a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((11 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt33 : ((157079632679489661923 : Int) * ((11 * 2 ^ 520 : Nat) : Int) - (1653997716676237635324878759431336625974312561141361837537325344713490723418083929195388458427216203648854751931532865073883557029756750968371647297257945521 : Int) * 100000000000000000000) * (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) = (5498275423174119774017938956223525279965419547697935034478762679586280513904714142115901536321910640189828189989949809314635837640219387327399400619772564064591642571439903 : Int) * 100000000000000000000 * ((11 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082F01AtanShifted.hi) = N3.frac (5498275423174119774017938956223525279965419547697935034478762679586280513904714142115901536321910640189828189989949809314635837640219387327399400619772564064591642571439903) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((11 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt42 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt43 : ((314159265358979323847 : Int) * ((11 * 2 ^ 520 : Nat) : Int) - (1653997716641898388454932577489677426634591176848062987037964938178767744090950786212038800624062803597406489705144205555236861514865928516721371986525472335 : Int) * 200000000000000000000) * (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) = (5498275423177394619814402743073047962775413640283311503516225856055002273518273949713152674565260568233653211003646352033572981354948367014868037130690674043348145273962721 : Int) * 200000000000000000000 * ((11 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082F01AtanShifted.lo) = N3.frac (5498275423177394619814402743073047962775413640283311503516225856055002273518273949713152674565260568233653211003646352033572981354948367014868037130690674043348145273962721) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G017082F01AtanPositive.lo = N3.frac (5498275423174119774017938956223525279965419547697935034478762679586280513904714142115901536321910640189828189989949809314635837640219387327399400619772564064591642571439903) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d30b5ae1fc226ff7
  have hBridge46 : q11EdgeS002G017082F01AtanPositive.hi = N3.frac (5498275423177394619814402743073047962775413640283311503516225856055002273518273949713152674565260568233653211003646352033572981354948367014868037130690674043348145273962721) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffc9ba3734d95ba0
  have hInt47 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt48 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt49 : (5498275423174119774017938956223525279965419547697935034478762679586280513904714142115901536321910640189828189989949809314635837640219387327399400619772564064591642571439903 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) = (5498275423174119774017938956223525279965419547697935034478762679586280513904714142115901536321910640189828189989949809314635837640219387327399400619772564064591642571439903 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082F01AtanShifted.hi) = q11EdgeS002G017082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt52 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt53 : (5498275423177394619814402743073047962775413640283311503516225856055002273518273949713152674565260568233653211003646352033572981354948367014868037130690674043348145273962721 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) = (5498275423177394619814402743073047962775413640283311503516225856055002273518273949713152674565260568233653211003646352033572981354948367014868037130690674043348145273962721 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082F01AtanShifted.lo) = q11EdgeS002G017082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G017082F01AtanValue_exact : atanI q11EdgeS002G017082F01AtanArgument = q11EdgeS002G017082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G017082F01AtanArgument q11EdgeS002G017082F01AtanMagnitude q11EdgeS002G017082F01AtanPositive q11EdgeS002G017082F01AtanValue
    q11EdgeS002G017082F01AtanMagnitude_exact q11EdgeS002G017082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F01AtanArgument = N3.frac (1223117716911582044989) (53615538137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53615538137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53615538137499999999 rfl
  have hInt7 : (0 : Int) * 53615538137500000000 ≤ (1223117716911582044989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1223117716911582044989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G017082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082F01AtanPositive.lo = N3.frac (5498275423174119774017938956223525279965419547697935034478762679586280513904714142115901536321910640189828189989949809314635837640219387327399400619772564064591642571439903) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d30b5ae1fc226ff7
  have hBridge10 : q11EdgeS002G017082F01AtanPositive.hi = N3.frac (5498275423177394619814402743073047962775413640283311503516225856055002273518273949713152674565260568233653211003646352033572981354948367014868037130690674043348145273962721) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffc9ba3734d95ba0
  have hInt11 : 0 < ((1049041748046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt12 : (1678942413552 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) ≤ (5498275423174119774017938956223525279965419547697935034478762679586280513904714142115901536321910640189828189989949809314635837640219387327399400619772564064591642571439903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3395075198611233549607360184846737559300843428838441353322794055583083159943640975496617054238250599039153352888359126638397293591011186443377148578492528449466115689545728 rfl
  have hInt13 : (5498275423174119774017938956223525279965419547697935034478762679586280513904714142115901536321910640189828189989949809314635837640219387327399400619772564064591642571439903 : Int) * 1099511627776 < ((1678942413552 : Int)+1) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 205654470074522507407148481663621508137462821808929915108826449322664016101501034874980047320243973826821999651956951471741688609462745915284231769821071550533884310454271 rfl
  have hBridge14 : (rdn q11EdgeS002G017082F01AtanPositive.lo) = N3.frac (1678942413552) 1099511627776 := root129_rdn_cert (1678942413552 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((1049041748046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt16 : ((1678942413554 : Int)-1) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) < (5498275423177394619814402743073047962775413640283311503516225856055002273518273949713152674565260568233653211003646352033572981354948367014868037130690674043348145273962721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3395076562310766956148639263387516951353870903339471169674975013413456757081469398139504543318276346260069276150142794937966154238817533151552067210129995245272836652138495 rfl
  have hInt17 : (5498275423177394619814402743073047962775413640283311503516225856055002273518273949713152674565260568233653211003646352033572981354948367014868037130690674043348145273962721 : Int) * 1099511627776 ≤ (1678942413554 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 205653106374989100865869403122842116084435347307900098756645491492290418963672612232092558240218226605906076390173283172172827961656399207109313138183604754727163347861504 rfl
  have hBridge18 : (rup q11EdgeS002G017082F01AtanPositive.hi) = N3.frac (1678942413554) 1099511627776 := root129_rup_cert (1678942413554 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G017082F01AtanValue.lo = N3.frac (104933900847) (68719476736) := rfl
  have hBridge20 : q11EdgeS002G017082F01AtanValue.hi = N3.frac (839471206777) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1678942413552 : Int) * 68719476736 = (104933900847 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G017082F01AtanPositive.lo) = q11EdgeS002G017082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1678942413554 : Int) * 549755813888 = (839471206777 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G017082F01AtanPositive.hi) = q11EdgeS002G017082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G017082F01 : EV := ⟨⟨((1826688344915 : Rat) / 1099511627776), ((228336043115 : Rat) / 137438953472)⟩, ⟨((1495243729773 : Rat) / 1099511627776), ((747621864887 : Rat) / 549755813888)⟩, ⟨((104933900847 : Rat) / 68719476736), ((839471206777 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G017082F01AtU_exact : edge q11EdgeS002G017082F01U q11EdgeS002G017082Y = q11EdgeS002G017082F01 := by
  refine q11Edge082_exact q11EdgeS002G017082F01U q11EdgeS002G017082Y q11EdgeS002G017082F01LogArgument q11EdgeS002G017082F01AtanArgument q11EdgeS002G017082F01LogValue q11EdgeS002G017082F01AtanValue q11EdgeS002G017082F01
    q11EdgeS002G017082F01LogArgument_exact q11EdgeS002G017082F01AtanArgument_exact q11EdgeS002G017082F01LogValue_exact q11EdgeS002G017082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082F01U = N3.frac (1223117716911582044989) (314254124249208805000) := rfl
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
  have hInt17 : 0 < (314254124249208805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314254124249208804999 rfl
  have hInt18 : (0 : Int) * 314254124249208805000 ≤ (1223117716911582044989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1223117716911582044989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G017082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62850824849841761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62850824849841760 rfl
  have hInt22 : (0 : Int) * 62850824849841761 ≤ (10723107627500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10723107627500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G017082F01LogValue.lo = N3.frac (1495243729773) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G017082F01LogValue.hi = N3.frac (747621864887) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1495243729773 : Int) * (1099511627776 : Int) = (1495243729773 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F01LogValue.lo) = N3.frac (1495243729773) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (747621864887 : Int) * (549755813888 : Int) = (747621864887 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F01LogValue.hi) = N3.frac (747621864887) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G017082F01AtanValue.lo = N3.frac (104933900847) (68719476736) := rfl
  have hBridge37 : q11EdgeS002G017082F01AtanValue.hi = N3.frac (839471206777) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1495243729773 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (395732101997 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F01LogValue.lo) - (1 : Rat)) = N3.frac (395732101997) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (345526063688568927065661767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1223117716911582044989 : Int) * (395732101997 : Int) * (345526063688568927065661767680000 : Int) = (484026945103191957658220790743033 : Int) * 314254124249208805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F01LogValue.lo) - (1 : Rat))) = N3.frac (484026945103191957658220790743033) (345526063688568927065661767680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134971118628347237135024128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10723107627500000 : Int) * (104933900847 : Int) * (134971118628347237135024128 : Int) = (35163047267368575327890625 : Int) * 62850824849841761 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS002G017082Y * q11EdgeS002G017082F01AtanValue.lo) = N3.frac (35163047267368575327890625) (134971118628347237135024128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (345526063688568927065661767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134971118628347237135024128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (345526063688568927065661767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((484026945103191957658220790743033 : Int) * 134971118628347237135024128 + (35163047267368575327890625 : Int) * 345526063688568927065661767680000) * (345526063688568927065661767680000 : Int) = (574044346107655510497620790743033 : Int) * 345526063688568927065661767680000 * 134971118628347237135024128 := rfl
  have hBridge57 : ((q11EdgeS002G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F01AtanValue.lo)) = N3.frac (574044346107655510497620790743033) (345526063688568927065661767680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((747621864887 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (197866050999 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F01LogValue.hi) - (1 : Rat)) = N3.frac (197866050999) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172763031844284463532830883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1223117716911582044989 : Int) * (197866050999 : Int) * (172763031844284463532830883840000 : Int) = (242013472552207537687566186394011 : Int) * 314254124249208805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F01LogValue.hi) - (1 : Rat))) = N3.frac (242013472552207537687566186394011) (172763031844284463532830883840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079768949026777897080193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10723107627500000 : Int) * (839471206777 : Int) * (1079768949026777897080193024 : Int) = (281304378139283699736484375 : Int) * 62850824849841761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G017082Y * q11EdgeS002G017082F01AtanValue.hi) = N3.frac (281304378139283699736484375) (1079768949026777897080193024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172763031844284463532830883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079768949026777897080193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172763031844284463532830883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((242013472552207537687566186394011 : Int) * 1079768949026777897080193024 + (281304378139283699736484375 : Int) * 172763031844284463532830883840000) * (172763031844284463532830883840000 : Int) = (287022173054492929645403686394011 : Int) * 172763031844284463532830883840000 * 1079768949026777897080193024 := rfl
  have hBridge77 : ((q11EdgeS002G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F01AtanValue.hi)) = N3.frac (287022173054492929645403686394011) (172763031844284463532830883840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (345526063688568927065661767680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1826688344915 : Int) * 345526063688568927065661767680000 ≤ (574044346107655510497620790743033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170986695824249472480047014084608 rfl
  have hInt80 : (574044346107655510497620790743033 : Int) * 1099511627776 < ((1826688344915 : Int)+1) * 345526063688568927065661767680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174539367864319454585614753595391 rfl
  have hBridge81 : (rdn ((q11EdgeS002G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F01AtanValue.lo))) = N3.frac (1826688344915) 1099511627776 := root129_rdn_cert (1826688344915 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172763031844284463532830883840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1826688344920 : Int)-1) * 172763031844284463532830883840000 < (287022173054492929645403686394011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125808204088194883292515098689535 rfl
  have hInt84 : (287022173054492929645403686394011 : Int) * 1099511627776 ≤ (1826688344920 : Int) * 172763031844284463532830883840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46954827756089580240315785150464 rfl
  have hBridge85 : (rup ((q11EdgeS002G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F01AtanValue.hi))) = N3.frac (1826688344920) 1099511627776 := root129_rup_cert (1826688344920 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G017082F01.g.lo = N3.frac (1826688344915) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1826688344915 : Int) * 1099511627776 = (1826688344915 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F01AtanValue.lo))) = q11EdgeS002G017082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G017082F01.g.hi = N3.frac (228336043115) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1826688344920 : Int) * 137438953472 = (228336043115 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G017082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082F01AtanValue.hi))) = q11EdgeS002G017082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G017082F01.l.lo = N3.frac (1495243729773) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1495243729773 : Int) * 1099511627776 = (1495243729773 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F01LogValue.lo) = q11EdgeS002G017082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G017082F01.l.hi = N3.frac (747621864887) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (747621864887 : Int) * 549755813888 = (747621864887 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082F01LogValue.hi) = q11EdgeS002G017082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G017082F01.a.lo = N3.frac (104933900847) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (104933900847 : Int) * 68719476736 = (104933900847 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS002G017082F01AtanValue.lo = q11EdgeS002G017082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G017082F01.a.hi = N3.frac (839471206777) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (839471206777 : Int) * 549755813888 = (839471206777 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G017082F01AtanValue.hi = q11EdgeS002G017082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G017082F01_exact : edge (q11EdgeS002G017082X + frequencyEdge 1) q11EdgeS002G017082Y = q11EdgeS002G017082F01 := by
  rw [q11EdgeS002G017082F01U_exact]
  exact q11EdgeS002G017082F01AtU_exact

end Li2Lean.P0.Q11Data
end
