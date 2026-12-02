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
def q11EdgeS002G017082P05U : Rat := ((238382085909855566557 : Rat) / 157127062124604402500)
def q11EdgeS002G017082P05LogArgument : Rat := ((57544675365177189079491577184759456834249 : Rat) / 24688913651909291369707167122382006250000)
def q11EdgeS002G017082P05AtanArgument : Rat := ((238382085909855566557 : Rat) / 26807769068750000000)
theorem q11EdgeS002G017082P05U_exact : q11EdgeS002G017082X - pinnedEdge 5 = q11EdgeS002G017082P05U := by
  have hBridge1 : q11EdgeS002G017082X = N3.frac (751736530537768837489) (314254124249208805000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314254124249208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157127062124604402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751736530537768837489 : Int) * 32 - (28 : Int) * 314254124249208805000) * (157127062124604402500 : Int) = (238382085909855566557 : Int) * 314254124249208805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G017082X - pinnedEdge 5) = N3.frac (238382085909855566557) (157127062124604402500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G017082P05U = N3.frac (238382085909855566557) (157127062124604402500) := rfl
  have hInt9 : (157127062124604402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (157127062124604402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (238382085909855566557 : Int) * 157127062124604402500 = (238382085909855566557 : Int) * 157127062124604402500 := rfl
  have hBridge12 : (q11EdgeS002G017082X - pinnedEdge 5) = q11EdgeS002G017082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G017082P05LogArgument_exact : q11EdgeS002G017082P05U ^ 2 + q11EdgeS002G017082Y ^ 2 = q11EdgeS002G017082P05LogArgument := by
  have hBridge1 : q11EdgeS002G017082P05U = N3.frac (238382085909855566557) (157127062124604402500) := rfl
  have hInt2 : (157127062124604402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (157127062124604402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24688913651909291369707167122382006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (238382085909855566557 : Int) * (238382085909855566557 : Int) * (24688913651909291369707167122382006250000 : Int) = (56826018882733759837265014684759456834249 : Int) * 157127062124604402500 * 157127062124604402500 := rfl
  have hBridge6 : (q11EdgeS002G017082P05U * q11EdgeS002G017082P05U) = N3.frac (56826018882733759837265014684759456834249) (24688913651909291369707167122382006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P05U ^ 2) = (q11EdgeS002G017082P05U * q11EdgeS002G017082P05U) := pow_two q11EdgeS002G017082P05U
  have hBridge8 : (q11EdgeS002G017082P05U ^ 2) = N3.frac (56826018882733759837265014684759456834249) (24688913651909291369707167122382006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((56826018882733759837265014684759456834249 : Int) * 3950226184305486619153146739581121 + (114985037190948678756250000000000 : Int) * 24688913651909291369707167122382006250000) * (24688913651909291369707167122382006250000 : Int) = (57544675365177189079491577184759456834249 : Int) * 24688913651909291369707167122382006250000 * 3950226184305486619153146739581121 := rfl
  have hBridge21 : ((q11EdgeS002G017082P05U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = N3.frac (57544675365177189079491577184759456834249) (24688913651909291369707167122382006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G017082P05LogArgument = N3.frac (57544675365177189079491577184759456834249) (24688913651909291369707167122382006250000) := rfl
  have hInt23 : (24688913651909291369707167122382006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24688913651909291369707167122382006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57544675365177189079491577184759456834249 : Int) * 24688913651909291369707167122382006250000 = (57544675365177189079491577184759456834249 : Int) * 24688913651909291369707167122382006250000 := rfl
  have hBridge26 : ((q11EdgeS002G017082P05U ^ 2) + (q11EdgeS002G017082Y ^ 2)) = q11EdgeS002G017082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G017082P05AtanArgument_exact : q11EdgeS002G017082P05U / q11EdgeS002G017082Y = q11EdgeS002G017082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G017082P05U = N3.frac (238382085909855566557) (157127062124604402500) := rfl
  have hBridge2 : q11EdgeS002G017082Y = N3.frac (10723107627500000) (62850824849841761) := rfl
  have hInt3 : (157127062124604402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26807769068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10723107627500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (238382085909855566557 : Int) * 62850824849841761 * (26807769068750000000 : Int) = (238382085909855566557 : Int) * 157127062124604402500 * (10723107627500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G017082P05U / q11EdgeS002G017082Y) = N3.frac (238382085909855566557) (26807769068750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G017082P05AtanArgument = N3.frac (238382085909855566557) (26807769068750000000) := rfl
  have hInt10 : (26807769068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26807769068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (238382085909855566557 : Int) * 26807769068750000000 = (238382085909855566557 : Int) * 26807769068750000000 := rfl
  have hBridge13 : (q11EdgeS002G017082P05U / q11EdgeS002G017082Y) = q11EdgeS002G017082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G017082P05LogK : Int := 1
def q11EdgeS002G017082P05LogDown : Rat := ((320341351247 : Rat) / 274877906944)
def q11EdgeS002G017082P05LogUp : Rat := ((1281365404989 : Rat) / 1099511627776)
def q11EdgeS002G017082P05LogY : Rat := ((45463444303 : Rat) / 595219258191)
theorem q11EdgeS002G017082P05LogK_exact : logRed q11EdgeS002G017082P05LogArgument = q11EdgeS002G017082P05LogK := by
  have hBridge1 : q11EdgeS002G017082P05LogArgument = N3.frac (57544675365177189079491577184759456834249) (24688913651909291369707167122382006250000) := rfl
  have hInt2 : (24688913651909291369707167122382006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1584198602774371650134400702603414271751 : Int) * 57544675365177189079491577184759456834249 + (3692434409869977186664361662828646944040 : Int) * 24688913651909291369707167122382006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G017082P05LogArgument.num = (57544675365177189079491577184759456834249 : Int) ∧ q11EdgeS002G017082P05LogArgument.den = (24688913651909291369707167122382006250000 : Nat) := N3.canonical hInt2 (-1584198602774371650134400702603414271751) (3692434409869977186664361662828646944040) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 57544675365177189079491577184759456834249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (57544675365177189079491577184759456834249 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 57544675365177189079491577184759456834249 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24688913651909291369707167122382006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24688913651909291369707167122382006250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24688913651909291369707167122382006250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (24688913651909291369707167122382006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49377827303818582739414334244764012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57544675365177189079491577184759456834249 : Int) * 1 * (49377827303818582739414334244764012500000 : Int) = (57544675365177189079491577184759456834249 : Int) * 24688913651909291369707167122382006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G017082P05LogArgument / pow2z (1 : Int)) = N3.frac (57544675365177189079491577184759456834249) (49377827303818582739414334244764012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (49377827303818582739414334244764012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49377827303818582739414334244764012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (57544675365177189079491577184759456834249 : Int) * 3 ≤ (4 : Int) * 49377827303818582739414334244764012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24877283119742763719182605424777679497253 rfl
  have hBridge42 : (q11EdgeS002G017082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (49377827303818582739414334244764012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49377827303818582739414334244764012499999 rfl
  have hInt45 : (2 : Int) * 49377827303818582739414334244764012500000 ≤ (57544675365177189079491577184759456834249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73878371487894401759646063064750345502747 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G017082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G017082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G017082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 57544675365177189079491577184759456834249 : Int) - (Nat.log2 24688913651909291369707167122382006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G017082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G017082P05LogDown_exact : rdn (q11EdgeS002G017082P05LogArgument / pow2z q11EdgeS002G017082P05LogK) = q11EdgeS002G017082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G017082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G017082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P05LogArgument = N3.frac (57544675365177189079491577184759456834249) (24688913651909291369707167122382006250000) := rfl
  have hInt10 : (24688913651909291369707167122382006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49377827303818582739414334244764012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57544675365177189079491577184759456834249 : Int) * 1 * (49377827303818582739414334244764012500000 : Int) = (57544675365177189079491577184759456834249 : Int) * 24688913651909291369707167122382006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P05LogArgument / pow2z q11EdgeS002G017082P05LogK) = N3.frac (57544675365177189079491577184759456834249) (49377827303818582739414334244764012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49377827303818582739414334244764012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1281365404988 : Int) * 49377827303818582739414334244764012500000 ≤ (57544675365177189079491577184759456834249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22436000686080219421977887284331466500224 rfl
  have hInt18 : (57544675365177189079491577184759456834249 : Int) * 1099511627776 < ((1281365404988 : Int)+1) * 49377827303818582739414334244764012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26941826617738363317436446960432545999775 rfl
  have hBridge19 : (rdn (q11EdgeS002G017082P05LogArgument / pow2z q11EdgeS002G017082P05LogK)) = N3.frac (1281365404988) 1099511627776 := root129_rdn_cert (1281365404988 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082P05LogDown = N3.frac (320341351247) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1281365404988 : Int) * 274877906944 = (320341351247 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G017082P05LogArgument / pow2z q11EdgeS002G017082P05LogK)) = q11EdgeS002G017082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082P05LogUp_exact : rup (q11EdgeS002G017082P05LogArgument / pow2z q11EdgeS002G017082P05LogK) = q11EdgeS002G017082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G017082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G017082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G017082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P05LogArgument = N3.frac (57544675365177189079491577184759456834249) (24688913651909291369707167122382006250000) := rfl
  have hInt10 : (24688913651909291369707167122382006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49377827303818582739414334244764012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57544675365177189079491577184759456834249 : Int) * 1 * (49377827303818582739414334244764012500000 : Int) = (57544675365177189079491577184759456834249 : Int) * 24688913651909291369707167122382006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P05LogArgument / pow2z q11EdgeS002G017082P05LogK) = N3.frac (57544675365177189079491577184759456834249) (49377827303818582739414334244764012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49377827303818582739414334244764012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1281365404989 : Int)-1) * 49377827303818582739414334244764012500000 < (57544675365177189079491577184759456834249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22436000686080219421977887284331466500223 rfl
  have hInt18 : (57544675365177189079491577184759456834249 : Int) * 1099511627776 ≤ (1281365404989 : Int) * 49377827303818582739414334244764012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26941826617738363317436446960432545999776 rfl
  have hBridge19 : (rup (q11EdgeS002G017082P05LogArgument / pow2z q11EdgeS002G017082P05LogK)) = N3.frac (1281365404989) 1099511627776 := root129_rup_cert (1281365404989 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G017082P05LogUp = N3.frac (1281365404989) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1281365404989 : Int) * 1099511627776 = (1281365404989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G017082P05LogArgument / pow2z q11EdgeS002G017082P05LogK)) = q11EdgeS002G017082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G017082P05LogY_exact : logCoordinate q11EdgeS002G017082P05LogDown = q11EdgeS002G017082P05LogY := by
  have hBridge1 : q11EdgeS002G017082P05LogDown = N3.frac (320341351247) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((320341351247 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (45463444303 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G017082P05LogDown - (1 : Rat)) = N3.frac (45463444303) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((320341351247 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (595219258191 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G017082P05LogDown + (1 : Rat)) = N3.frac (595219258191) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45463444303 : Int) * 274877906944 * (595219258191 : Int) = (45463444303 : Int) * 274877906944 * (595219258191 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G017082P05LogDown - (1 : Rat)) / (q11EdgeS002G017082P05LogDown + (1 : Rat))) = N3.frac (45463444303) (595219258191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G017082P05LogDown = ((q11EdgeS002G017082P05LogDown - (1 : Rat)) / (q11EdgeS002G017082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G017082P05LogDown = N3.frac (45463444303) (595219258191) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G017082P05LogY = N3.frac (45463444303) (595219258191) := rfl
  have hInt23 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45463444303 : Int) * 595219258191 = (45463444303 : Int) * 595219258191 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G017082P05LogDown = q11EdgeS002G017082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G017082P05LogH0 : Rat := ((717721451309036432421392596536597431361702010260945392551755669982703249326752090523996866799520905409797093195134618244 : Rat) / 716323530433905714111164835985548679671923583240010434468199386236801573201089008077501672497266231116513983288618254795)
def q11EdgeS002G017082P05LogH1 : Rat := ((676328861527181244501502099106631788875582097223549958464917362420945949949251584819024770159961 : Rat) / 2021879500036034540352781261330763036328458479724879836202035809353188065508283547632742931041195)
def q11EdgeS002G017082P05LogH2 : Rat := ((1146160817576599087757256649659567302928147408577030927977783500045299744 : Rat) / 5706913899910145972382446123161795772714154019871716119761195863787315595)
def q11EdgeS002G017082P05LogH3 : Rat := ((462332995258741031868416207982553410582049516925 : Rat) / 3221642660742856291815706060420287086449759207599)
def q11EdgeS002G017082P05LogH4 : Rat := ((145027701535070939811836 : Rat) / 1299048539511962508839097)
def q11EdgeS002G017082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082P05LogP1 : Rat := ((2066924767891983155809 : Rat) / 354285965321444320592481)
def q11EdgeS002G017082P05LogP2 : Rat := ((4272177996125328442772517993252982770444481 : Rat) / 125518545223747647733079456899491704666873735361)
def q11EdgeS002G017082P05LogP3 : Rat := ((8830270513034582205537699825868587241975004718644298976007140129 : Rat) / 44469458960338799784798281479182824202967433921078307426710617120420641)
def q11EdgeS002G017082P05LogP4 : Rat := ((18251504830577426846987100427146723224139571470525068435695904642235030969382303359361 : Rat) / 15754905195085983431320373464915036646715260880973089632743136176778088822142469202333061800321)
def q11EdgeS002G017082P05LogP5 : Rat := ((37724487385620657338210018281080235777388918612136360653065665555023587753466237536131027599767206981678049 : Rat) / 5581741795588875694372713007679600101339664284987094294557397814832220050917576686318194850628048554154654415235986401)
def q11EdgeS002G017082P05LogP6 : Rat := ((77973677333368023628669308093365092788062184777025066644664966035774743349112145799504537539131170203408106575606466789442136641 : Rat) / 1977532780225256767851602805528276752303583961932764337451050302240045450123573294860918341681891238149661542455575043559795055792124778850881)
theorem q11EdgeS002G017082P05LogH6_exact : hsum (q11EdgeS002G017082P05LogY ^ 2) 6 0 = q11EdgeS002G017082P05LogH6 := by
  have hBridge1 : q11EdgeS002G017082P05LogY = N3.frac (45463444303) (595219258191) := rfl
  have hInt2 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45463444303 : Int) * (45463444303 : Int) * (354285965321444320592481 : Int) = (2066924767891983155809 : Int) * 595219258191 * 595219258191 := rfl
  have hBridge6 : (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) = N3.frac (2066924767891983155809) (354285965321444320592481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P05LogY ^ 2) = (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) := pow_two q11EdgeS002G017082P05LogY
  have hBridge8 : (q11EdgeS002G017082P05LogY ^ 2) = N3.frac (2066924767891983155809) (354285965321444320592481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G017082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G017082P05LogH5_exact : hsum (q11EdgeS002G017082P05LogY ^ 2) 5 1 = q11EdgeS002G017082P05LogH5 := by
  have hBridge1 : q11EdgeS002G017082P05LogY = N3.frac (45463444303) (595219258191) := rfl
  have hInt2 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45463444303 : Int) * (45463444303 : Int) * (354285965321444320592481 : Int) = (2066924767891983155809 : Int) * 595219258191 * 595219258191 := rfl
  have hBridge6 : (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) = N3.frac (2066924767891983155809) (354285965321444320592481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P05LogY ^ 2) = (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) := pow_two q11EdgeS002G017082P05LogY
  have hBridge8 : (q11EdgeS002G017082P05LogY ^ 2) = N3.frac (2066924767891983155809) (354285965321444320592481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2066924767891983155809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 354285965321444320592481 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G017082P05LogY ^ 2) * q11EdgeS002G017082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082P05LogY ^ 2) * q11EdgeS002G017082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G017082P05LogY ^ 2) * q11EdgeS002G017082P05LogH6)) = q11EdgeS002G017082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P05LogY ^ 2) 5 0 q11EdgeS002G017082P05LogH6 q11EdgeS002G017082P05LogH5 q11EdgeS002G017082P05LogH6_exact hBridge32
theorem q11EdgeS002G017082P05LogH4_exact : hsum (q11EdgeS002G017082P05LogY ^ 2) 4 2 = q11EdgeS002G017082P05LogH4 := by
  have hBridge1 : q11EdgeS002G017082P05LogY = N3.frac (45463444303) (595219258191) := rfl
  have hInt2 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45463444303 : Int) * (45463444303 : Int) * (354285965321444320592481 : Int) = (2066924767891983155809 : Int) * 595219258191 * 595219258191 := rfl
  have hBridge6 : (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) = N3.frac (2066924767891983155809) (354285965321444320592481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P05LogY ^ 2) = (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) := pow_two q11EdgeS002G017082P05LogY
  have hBridge8 : (q11EdgeS002G017082P05LogY ^ 2) = N3.frac (2066924767891983155809) (354285965321444320592481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P05LogH4 = N3.frac (145027701535070939811836) (1299048539511962508839097) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3897145618535887526517291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2066924767891983155809 : Int) * (1 : Int) * (3897145618535887526517291 : Int) = (2066924767891983155809 : Int) * 354285965321444320592481 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G017082P05LogY ^ 2) * q11EdgeS002G017082P05LogH5) = N3.frac (2066924767891983155809) (3897145618535887526517291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3897145618535887526517291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1299048539511962508839097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3897145618535887526517291 + (2066924767891983155809 : Int) * 9) * (1299048539511962508839097 : Int) = (145027701535070939811836 : Int) * 9 * 3897145618535887526517291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082P05LogY ^ 2) * q11EdgeS002G017082P05LogH5)) = N3.frac (145027701535070939811836) (1299048539511962508839097) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1299048539511962508839097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1299048539511962508839097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (145027701535070939811836 : Int) * 1299048539511962508839097 = (145027701535070939811836 : Int) * 1299048539511962508839097 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G017082P05LogY ^ 2) * q11EdgeS002G017082P05LogH5)) = q11EdgeS002G017082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P05LogY ^ 2) 4 1 q11EdgeS002G017082P05LogH5 q11EdgeS002G017082P05LogH4 q11EdgeS002G017082P05LogH5_exact hBridge32
theorem q11EdgeS002G017082P05LogH3_exact : hsum (q11EdgeS002G017082P05LogY ^ 2) 3 3 = q11EdgeS002G017082P05LogH3 := by
  have hBridge1 : q11EdgeS002G017082P05LogY = N3.frac (45463444303) (595219258191) := rfl
  have hInt2 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45463444303 : Int) * (45463444303 : Int) * (354285965321444320592481 : Int) = (2066924767891983155809 : Int) * 595219258191 * 595219258191 := rfl
  have hBridge6 : (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) = N3.frac (2066924767891983155809) (354285965321444320592481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P05LogY ^ 2) = (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) := pow_two q11EdgeS002G017082P05LogY
  have hBridge8 : (q11EdgeS002G017082P05LogY ^ 2) = N3.frac (2066924767891983155809) (354285965321444320592481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P05LogH3 = N3.frac (462332995258741031868416207982553410582049516925) (3221642660742856291815706060420287086449759207599) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P05LogH4 = N3.frac (145027701535070939811836) (1299048539511962508839097) := rfl
  have hInt19 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1299048539511962508839097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (460234665820408041687958008631469583778537029657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2066924767891983155809 : Int) * (145027701535070939811836 : Int) * (460234665820408041687958008631469583778537029657 : Int) = (299761348333284311494028478726260971930355324 : Int) * 354285965321444320592481 * 1299048539511962508839097 := rfl
  have hBridge23 : ((q11EdgeS002G017082P05LogY ^ 2) * q11EdgeS002G017082P05LogH4) = N3.frac (299761348333284311494028478726260971930355324) (460234665820408041687958008631469583778537029657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (460234665820408041687958008631469583778537029657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3221642660742856291815706060420287086449759207599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 460234665820408041687958008631469583778537029657 + (299761348333284311494028478726260971930355324 : Int) * 7) * (3221642660742856291815706060420287086449759207599 : Int) = (462332995258741031868416207982553410582049516925 : Int) * 7 * 460234665820408041687958008631469583778537029657 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082P05LogY ^ 2) * q11EdgeS002G017082P05LogH4)) = N3.frac (462332995258741031868416207982553410582049516925) (3221642660742856291815706060420287086449759207599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3221642660742856291815706060420287086449759207599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3221642660742856291815706060420287086449759207599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (462332995258741031868416207982553410582049516925 : Int) * 3221642660742856291815706060420287086449759207599 = (462332995258741031868416207982553410582049516925 : Int) * 3221642660742856291815706060420287086449759207599 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G017082P05LogY ^ 2) * q11EdgeS002G017082P05LogH4)) = q11EdgeS002G017082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P05LogY ^ 2) 3 2 q11EdgeS002G017082P05LogH4 q11EdgeS002G017082P05LogH3 q11EdgeS002G017082P05LogH4_exact hBridge32
theorem q11EdgeS002G017082P05LogH2_exact : hsum (q11EdgeS002G017082P05LogY ^ 2) 2 4 = q11EdgeS002G017082P05LogH2 := by
  have hBridge1 : q11EdgeS002G017082P05LogY = N3.frac (45463444303) (595219258191) := rfl
  have hInt2 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45463444303 : Int) * (45463444303 : Int) * (354285965321444320592481 : Int) = (2066924767891983155809 : Int) * 595219258191 * 595219258191 := rfl
  have hBridge6 : (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) = N3.frac (2066924767891983155809) (354285965321444320592481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P05LogY ^ 2) = (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) := pow_two q11EdgeS002G017082P05LogY
  have hBridge8 : (q11EdgeS002G017082P05LogY ^ 2) = N3.frac (2066924767891983155809) (354285965321444320592481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P05LogH2 = N3.frac (1146160817576599087757256649659567302928147408577030927977783500045299744) (5706913899910145972382446123161795772714154019871716119761195863787315595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P05LogH3 = N3.frac (462332995258741031868416207982553410582049516925) (3221642660742856291815706060420287086449759207599) := rfl
  have hInt19 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3221642660742856291815706060420287086449759207599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1141382779982029194476489224632359154542830803974343223952239172757463119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2066924767891983155809 : Int) * (462332995258741031868416207982553410582049516925 : Int) * (1141382779982029194476489224632359154542830803974343223952239172757463119 : Int) = (955607518913978656153485005441629677063320920537540805108865457567325 : Int) * 354285965321444320592481 * 3221642660742856291815706060420287086449759207599 := rfl
  have hBridge23 : ((q11EdgeS002G017082P05LogY ^ 2) * q11EdgeS002G017082P05LogH3) = N3.frac (955607518913978656153485005441629677063320920537540805108865457567325) (1141382779982029194476489224632359154542830803974343223952239172757463119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1141382779982029194476489224632359154542830803974343223952239172757463119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5706913899910145972382446123161795772714154019871716119761195863787315595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1141382779982029194476489224632359154542830803974343223952239172757463119 + (955607518913978656153485005441629677063320920537540805108865457567325 : Int) * 5) * (5706913899910145972382446123161795772714154019871716119761195863787315595 : Int) = (1146160817576599087757256649659567302928147408577030927977783500045299744 : Int) * 5 * 1141382779982029194476489224632359154542830803974343223952239172757463119 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082P05LogY ^ 2) * q11EdgeS002G017082P05LogH3)) = N3.frac (1146160817576599087757256649659567302928147408577030927977783500045299744) (5706913899910145972382446123161795772714154019871716119761195863787315595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5706913899910145972382446123161795772714154019871716119761195863787315595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5706913899910145972382446123161795772714154019871716119761195863787315595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1146160817576599087757256649659567302928147408577030927977783500045299744 : Int) * 5706913899910145972382446123161795772714154019871716119761195863787315595 = (1146160817576599087757256649659567302928147408577030927977783500045299744 : Int) * 5706913899910145972382446123161795772714154019871716119761195863787315595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G017082P05LogY ^ 2) * q11EdgeS002G017082P05LogH3)) = q11EdgeS002G017082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P05LogY ^ 2) 2 3 q11EdgeS002G017082P05LogH3 q11EdgeS002G017082P05LogH2 q11EdgeS002G017082P05LogH3_exact hBridge32
theorem q11EdgeS002G017082P05LogH1_exact : hsum (q11EdgeS002G017082P05LogY ^ 2) 1 5 = q11EdgeS002G017082P05LogH1 := by
  have hBridge1 : q11EdgeS002G017082P05LogY = N3.frac (45463444303) (595219258191) := rfl
  have hInt2 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45463444303 : Int) * (45463444303 : Int) * (354285965321444320592481 : Int) = (2066924767891983155809 : Int) * 595219258191 * 595219258191 := rfl
  have hBridge6 : (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) = N3.frac (2066924767891983155809) (354285965321444320592481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P05LogY ^ 2) = (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) := pow_two q11EdgeS002G017082P05LogY
  have hBridge8 : (q11EdgeS002G017082P05LogY ^ 2) = N3.frac (2066924767891983155809) (354285965321444320592481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P05LogH1 = N3.frac (676328861527181244501502099106631788875582097223549958464917362420945949949251584819024770159961) (2021879500036034540352781261330763036328458479724879836202035809353188065508283547632742931041195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P05LogH2 = N3.frac (1146160817576599087757256649659567302928147408577030927977783500045299744) (5706913899910145972382446123161795772714154019871716119761195863787315595) := rfl
  have hInt19 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5706913899910145972382446123161795772714154019871716119761195863787315595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2021879500036034540352781261330763036328458479724879836202035809353188065508283547632742931041195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2066924767891983155809 : Int) * (1146160817576599087757256649659567302928147408577030927977783500045299744 : Int) * (2021879500036034540352781261330763036328458479724879836202035809353188065508283547632742931041195 : Int) = (2369028181836397717241678663044110099429270648590013064238759303216594779823735608110459812896 : Int) * 354285965321444320592481 * 5706913899910145972382446123161795772714154019871716119761195863787315595 := rfl
  have hBridge23 : ((q11EdgeS002G017082P05LogY ^ 2) * q11EdgeS002G017082P05LogH2) = N3.frac (2369028181836397717241678663044110099429270648590013064238759303216594779823735608110459812896) (2021879500036034540352781261330763036328458479724879836202035809353188065508283547632742931041195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2021879500036034540352781261330763036328458479724879836202035809353188065508283547632742931041195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2021879500036034540352781261330763036328458479724879836202035809353188065508283547632742931041195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2021879500036034540352781261330763036328458479724879836202035809353188065508283547632742931041195 + (2369028181836397717241678663044110099429270648590013064238759303216594779823735608110459812896 : Int) * 3) * (2021879500036034540352781261330763036328458479724879836202035809353188065508283547632742931041195 : Int) = (676328861527181244501502099106631788875582097223549958464917362420945949949251584819024770159961 : Int) * 3 * 2021879500036034540352781261330763036328458479724879836202035809353188065508283547632742931041195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082P05LogY ^ 2) * q11EdgeS002G017082P05LogH2)) = N3.frac (676328861527181244501502099106631788875582097223549958464917362420945949949251584819024770159961) (2021879500036034540352781261330763036328458479724879836202035809353188065508283547632742931041195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2021879500036034540352781261330763036328458479724879836202035809353188065508283547632742931041195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2021879500036034540352781261330763036328458479724879836202035809353188065508283547632742931041195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (676328861527181244501502099106631788875582097223549958464917362420945949949251584819024770159961 : Int) * 2021879500036034540352781261330763036328458479724879836202035809353188065508283547632742931041195 = (676328861527181244501502099106631788875582097223549958464917362420945949949251584819024770159961 : Int) * 2021879500036034540352781261330763036328458479724879836202035809353188065508283547632742931041195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G017082P05LogY ^ 2) * q11EdgeS002G017082P05LogH2)) = q11EdgeS002G017082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P05LogY ^ 2) 1 4 q11EdgeS002G017082P05LogH2 q11EdgeS002G017082P05LogH1 q11EdgeS002G017082P05LogH2_exact hBridge32
theorem q11EdgeS002G017082P05LogH0_exact : hsum (q11EdgeS002G017082P05LogY ^ 2) 0 6 = q11EdgeS002G017082P05LogH0 := by
  have hBridge1 : q11EdgeS002G017082P05LogY = N3.frac (45463444303) (595219258191) := rfl
  have hInt2 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45463444303 : Int) * (45463444303 : Int) * (354285965321444320592481 : Int) = (2066924767891983155809 : Int) * 595219258191 * 595219258191 := rfl
  have hBridge6 : (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) = N3.frac (2066924767891983155809) (354285965321444320592481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P05LogY ^ 2) = (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) := pow_two q11EdgeS002G017082P05LogY
  have hBridge8 : (q11EdgeS002G017082P05LogY ^ 2) = N3.frac (2066924767891983155809) (354285965321444320592481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G017082P05LogH0 = N3.frac (717721451309036432421392596536597431361702010260945392551755669982703249326752090523996866799520905409797093195134618244) (716323530433905714111164835985548679671923583240010434468199386236801573201089008077501672497266231116513983288618254795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G017082P05LogH1 = N3.frac (676328861527181244501502099106631788875582097223549958464917362420945949949251584819024770159961) (2021879500036034540352781261330763036328458479724879836202035809353188065508283547632742931041195) := rfl
  have hInt19 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2021879500036034540352781261330763036328458479724879836202035809353188065508283547632742931041195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (716323530433905714111164835985548679671923583240010434468199386236801573201089008077501672497266231116513983288618254795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2066924767891983155809 : Int) * (676328861527181244501502099106631788875582097223549958464917362420945949949251584819024770159961 : Int) * (716323530433905714111164835985548679671923583240010434468199386236801573201089008077501672497266231116513983288618254795 : Int) = (1397920875130718310227760551048751689778427020934958083556283745901676125663082446495194302254674293283109906516363449 : Int) * 354285965321444320592481 * 2021879500036034540352781261330763036328458479724879836202035809353188065508283547632742931041195 := rfl
  have hBridge23 : ((q11EdgeS002G017082P05LogY ^ 2) * q11EdgeS002G017082P05LogH1) = N3.frac (1397920875130718310227760551048751689778427020934958083556283745901676125663082446495194302254674293283109906516363449) (716323530433905714111164835985548679671923583240010434468199386236801573201089008077501672497266231116513983288618254795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (716323530433905714111164835985548679671923583240010434468199386236801573201089008077501672497266231116513983288618254795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (716323530433905714111164835985548679671923583240010434468199386236801573201089008077501672497266231116513983288618254795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 716323530433905714111164835985548679671923583240010434468199386236801573201089008077501672497266231116513983288618254795 + (1397920875130718310227760551048751689778427020934958083556283745901676125663082446495194302254674293283109906516363449 : Int) * 1) * (716323530433905714111164835985548679671923583240010434468199386236801573201089008077501672497266231116513983288618254795 : Int) = (717721451309036432421392596536597431361702010260945392551755669982703249326752090523996866799520905409797093195134618244 : Int) * 1 * 716323530433905714111164835985548679671923583240010434468199386236801573201089008077501672497266231116513983288618254795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082P05LogY ^ 2) * q11EdgeS002G017082P05LogH1)) = N3.frac (717721451309036432421392596536597431361702010260945392551755669982703249326752090523996866799520905409797093195134618244) (716323530433905714111164835985548679671923583240010434468199386236801573201089008077501672497266231116513983288618254795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (716323530433905714111164835985548679671923583240010434468199386236801573201089008077501672497266231116513983288618254795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (716323530433905714111164835985548679671923583240010434468199386236801573201089008077501672497266231116513983288618254795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (717721451309036432421392596536597431361702010260945392551755669982703249326752090523996866799520905409797093195134618244 : Int) * 716323530433905714111164835985548679671923583240010434468199386236801573201089008077501672497266231116513983288618254795 = (717721451309036432421392596536597431361702010260945392551755669982703249326752090523996866799520905409797093195134618244 : Int) * 716323530433905714111164835985548679671923583240010434468199386236801573201089008077501672497266231116513983288618254795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G017082P05LogY ^ 2) * q11EdgeS002G017082P05LogH1)) = q11EdgeS002G017082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G017082P05LogY ^ 2) 0 5 q11EdgeS002G017082P05LogH1 q11EdgeS002G017082P05LogH0 q11EdgeS002G017082P05LogH1_exact hBridge32
theorem q11EdgeS002G017082P05LogP0_exact : (q11EdgeS002G017082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G017082P05LogP0 := by
  have hBridge1 : q11EdgeS002G017082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G017082P05LogP1_exact : (q11EdgeS002G017082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G017082P05LogP1 := by
  have hBridge1 : q11EdgeS002G017082P05LogP1 = N3.frac (2066924767891983155809) (354285965321444320592481) := rfl
  have hBridge2 : q11EdgeS002G017082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082P05LogY = N3.frac (45463444303) (595219258191) := rfl
  have hInt4 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45463444303 : Int) * (45463444303 : Int) * (354285965321444320592481 : Int) = (2066924767891983155809 : Int) * 595219258191 * 595219258191 := rfl
  have hBridge8 : (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) = N3.frac (2066924767891983155809) (354285965321444320592481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P05LogY ^ 2) = (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) := pow_two q11EdgeS002G017082P05LogY
  have hBridge10 : (q11EdgeS002G017082P05LogY ^ 2) = N3.frac (2066924767891983155809) (354285965321444320592481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2066924767891983155809 : Int) * (354285965321444320592481 : Int) = (2066924767891983155809 : Int) * 1 * 354285965321444320592481 := rfl
  have hBridge15 : (q11EdgeS002G017082P05LogP0 * (q11EdgeS002G017082P05LogY ^ 2)) = N3.frac (2066924767891983155809) (354285965321444320592481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2066924767891983155809 : Int) * 354285965321444320592481 = (2066924767891983155809 : Int) * 354285965321444320592481 := rfl
  have hBridge19 : (q11EdgeS002G017082P05LogP0 * (q11EdgeS002G017082P05LogY ^ 2)) = q11EdgeS002G017082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P05LogY ^ 2) 0 q11EdgeS002G017082P05LogP0 q11EdgeS002G017082P05LogP1 q11EdgeS002G017082P05LogP0_exact hBridge19
theorem q11EdgeS002G017082P05LogP2_exact : (q11EdgeS002G017082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G017082P05LogP2 := by
  have hBridge1 : q11EdgeS002G017082P05LogP2 = N3.frac (4272177996125328442772517993252982770444481) (125518545223747647733079456899491704666873735361) := rfl
  have hBridge2 : q11EdgeS002G017082P05LogP1 = N3.frac (2066924767891983155809) (354285965321444320592481) := rfl
  have hBridge3 : q11EdgeS002G017082P05LogY = N3.frac (45463444303) (595219258191) := rfl
  have hInt4 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45463444303 : Int) * (45463444303 : Int) * (354285965321444320592481 : Int) = (2066924767891983155809 : Int) * 595219258191 * 595219258191 := rfl
  have hBridge8 : (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) = N3.frac (2066924767891983155809) (354285965321444320592481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P05LogY ^ 2) = (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) := pow_two q11EdgeS002G017082P05LogY
  have hBridge10 : (q11EdgeS002G017082P05LogY ^ 2) = N3.frac (2066924767891983155809) (354285965321444320592481) := hBridge9.trans hBridge8
  have hInt11 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (125518545223747647733079456899491704666873735361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2066924767891983155809 : Int) * (2066924767891983155809 : Int) * (125518545223747647733079456899491704666873735361 : Int) = (4272177996125328442772517993252982770444481 : Int) * 354285965321444320592481 * 354285965321444320592481 := rfl
  have hBridge15 : (q11EdgeS002G017082P05LogP1 * (q11EdgeS002G017082P05LogY ^ 2)) = N3.frac (4272177996125328442772517993252982770444481) (125518545223747647733079456899491704666873735361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (125518545223747647733079456899491704666873735361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (125518545223747647733079456899491704666873735361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4272177996125328442772517993252982770444481 : Int) * 125518545223747647733079456899491704666873735361 = (4272177996125328442772517993252982770444481 : Int) * 125518545223747647733079456899491704666873735361 := rfl
  have hBridge19 : (q11EdgeS002G017082P05LogP1 * (q11EdgeS002G017082P05LogY ^ 2)) = q11EdgeS002G017082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P05LogY ^ 2) 1 q11EdgeS002G017082P05LogP1 q11EdgeS002G017082P05LogP2 q11EdgeS002G017082P05LogP1_exact hBridge19
theorem q11EdgeS002G017082P05LogP3_exact : (q11EdgeS002G017082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G017082P05LogP3 := by
  have hBridge1 : q11EdgeS002G017082P05LogP3 = N3.frac (8830270513034582205537699825868587241975004718644298976007140129) (44469458960338799784798281479182824202967433921078307426710617120420641) := rfl
  have hBridge2 : q11EdgeS002G017082P05LogP2 = N3.frac (4272177996125328442772517993252982770444481) (125518545223747647733079456899491704666873735361) := rfl
  have hBridge3 : q11EdgeS002G017082P05LogY = N3.frac (45463444303) (595219258191) := rfl
  have hInt4 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45463444303 : Int) * (45463444303 : Int) * (354285965321444320592481 : Int) = (2066924767891983155809 : Int) * 595219258191 * 595219258191 := rfl
  have hBridge8 : (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) = N3.frac (2066924767891983155809) (354285965321444320592481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P05LogY ^ 2) = (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) := pow_two q11EdgeS002G017082P05LogY
  have hBridge10 : (q11EdgeS002G017082P05LogY ^ 2) = N3.frac (2066924767891983155809) (354285965321444320592481) := hBridge9.trans hBridge8
  have hInt11 : (125518545223747647733079456899491704666873735361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44469458960338799784798281479182824202967433921078307426710617120420641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4272177996125328442772517993252982770444481 : Int) * (2066924767891983155809 : Int) * (44469458960338799784798281479182824202967433921078307426710617120420641 : Int) = (8830270513034582205537699825868587241975004718644298976007140129 : Int) * 125518545223747647733079456899491704666873735361 * 354285965321444320592481 := rfl
  have hBridge15 : (q11EdgeS002G017082P05LogP2 * (q11EdgeS002G017082P05LogY ^ 2)) = N3.frac (8830270513034582205537699825868587241975004718644298976007140129) (44469458960338799784798281479182824202967433921078307426710617120420641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44469458960338799784798281479182824202967433921078307426710617120420641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44469458960338799784798281479182824202967433921078307426710617120420641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8830270513034582205537699825868587241975004718644298976007140129 : Int) * 44469458960338799784798281479182824202967433921078307426710617120420641 = (8830270513034582205537699825868587241975004718644298976007140129 : Int) * 44469458960338799784798281479182824202967433921078307426710617120420641 := rfl
  have hBridge19 : (q11EdgeS002G017082P05LogP2 * (q11EdgeS002G017082P05LogY ^ 2)) = q11EdgeS002G017082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P05LogY ^ 2) 2 q11EdgeS002G017082P05LogP2 q11EdgeS002G017082P05LogP3 q11EdgeS002G017082P05LogP2_exact hBridge19
theorem q11EdgeS002G017082P05LogP4_exact : (q11EdgeS002G017082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G017082P05LogP4 := by
  have hBridge1 : q11EdgeS002G017082P05LogP4 = N3.frac (18251504830577426846987100427146723224139571470525068435695904642235030969382303359361) (15754905195085983431320373464915036646715260880973089632743136176778088822142469202333061800321) := rfl
  have hBridge2 : q11EdgeS002G017082P05LogP3 = N3.frac (8830270513034582205537699825868587241975004718644298976007140129) (44469458960338799784798281479182824202967433921078307426710617120420641) := rfl
  have hBridge3 : q11EdgeS002G017082P05LogY = N3.frac (45463444303) (595219258191) := rfl
  have hInt4 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45463444303 : Int) * (45463444303 : Int) * (354285965321444320592481 : Int) = (2066924767891983155809 : Int) * 595219258191 * 595219258191 := rfl
  have hBridge8 : (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) = N3.frac (2066924767891983155809) (354285965321444320592481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P05LogY ^ 2) = (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) := pow_two q11EdgeS002G017082P05LogY
  have hBridge10 : (q11EdgeS002G017082P05LogY ^ 2) = N3.frac (2066924767891983155809) (354285965321444320592481) := hBridge9.trans hBridge8
  have hInt11 : (44469458960338799784798281479182824202967433921078307426710617120420641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15754905195085983431320373464915036646715260880973089632743136176778088822142469202333061800321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8830270513034582205537699825868587241975004718644298976007140129 : Int) * (2066924767891983155809 : Int) * (15754905195085983431320373464915036646715260880973089632743136176778088822142469202333061800321 : Int) = (18251504830577426846987100427146723224139571470525068435695904642235030969382303359361 : Int) * 44469458960338799784798281479182824202967433921078307426710617120420641 * 354285965321444320592481 := rfl
  have hBridge15 : (q11EdgeS002G017082P05LogP3 * (q11EdgeS002G017082P05LogY ^ 2)) = N3.frac (18251504830577426846987100427146723224139571470525068435695904642235030969382303359361) (15754905195085983431320373464915036646715260880973089632743136176778088822142469202333061800321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15754905195085983431320373464915036646715260880973089632743136176778088822142469202333061800321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15754905195085983431320373464915036646715260880973089632743136176778088822142469202333061800321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18251504830577426846987100427146723224139571470525068435695904642235030969382303359361 : Int) * 15754905195085983431320373464915036646715260880973089632743136176778088822142469202333061800321 = (18251504830577426846987100427146723224139571470525068435695904642235030969382303359361 : Int) * 15754905195085983431320373464915036646715260880973089632743136176778088822142469202333061800321 := rfl
  have hBridge19 : (q11EdgeS002G017082P05LogP3 * (q11EdgeS002G017082P05LogY ^ 2)) = q11EdgeS002G017082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P05LogY ^ 2) 3 q11EdgeS002G017082P05LogP3 q11EdgeS002G017082P05LogP4 q11EdgeS002G017082P05LogP3_exact hBridge19
theorem q11EdgeS002G017082P05LogP5_exact : (q11EdgeS002G017082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G017082P05LogP5 := by
  have hBridge1 : q11EdgeS002G017082P05LogP5 = N3.frac (37724487385620657338210018281080235777388918612136360653065665555023587753466237536131027599767206981678049) (5581741795588875694372713007679600101339664284987094294557397814832220050917576686318194850628048554154654415235986401) := rfl
  have hBridge2 : q11EdgeS002G017082P05LogP4 = N3.frac (18251504830577426846987100427146723224139571470525068435695904642235030969382303359361) (15754905195085983431320373464915036646715260880973089632743136176778088822142469202333061800321) := rfl
  have hBridge3 : q11EdgeS002G017082P05LogY = N3.frac (45463444303) (595219258191) := rfl
  have hInt4 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45463444303 : Int) * (45463444303 : Int) * (354285965321444320592481 : Int) = (2066924767891983155809 : Int) * 595219258191 * 595219258191 := rfl
  have hBridge8 : (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) = N3.frac (2066924767891983155809) (354285965321444320592481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P05LogY ^ 2) = (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) := pow_two q11EdgeS002G017082P05LogY
  have hBridge10 : (q11EdgeS002G017082P05LogY ^ 2) = N3.frac (2066924767891983155809) (354285965321444320592481) := hBridge9.trans hBridge8
  have hInt11 : (15754905195085983431320373464915036646715260880973089632743136176778088822142469202333061800321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5581741795588875694372713007679600101339664284987094294557397814832220050917576686318194850628048554154654415235986401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18251504830577426846987100427146723224139571470525068435695904642235030969382303359361 : Int) * (2066924767891983155809 : Int) * (5581741795588875694372713007679600101339664284987094294557397814832220050917576686318194850628048554154654415235986401 : Int) = (37724487385620657338210018281080235777388918612136360653065665555023587753466237536131027599767206981678049 : Int) * 15754905195085983431320373464915036646715260880973089632743136176778088822142469202333061800321 * 354285965321444320592481 := rfl
  have hBridge15 : (q11EdgeS002G017082P05LogP4 * (q11EdgeS002G017082P05LogY ^ 2)) = N3.frac (37724487385620657338210018281080235777388918612136360653065665555023587753466237536131027599767206981678049) (5581741795588875694372713007679600101339664284987094294557397814832220050917576686318194850628048554154654415235986401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5581741795588875694372713007679600101339664284987094294557397814832220050917576686318194850628048554154654415235986401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5581741795588875694372713007679600101339664284987094294557397814832220050917576686318194850628048554154654415235986401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37724487385620657338210018281080235777388918612136360653065665555023587753466237536131027599767206981678049 : Int) * 5581741795588875694372713007679600101339664284987094294557397814832220050917576686318194850628048554154654415235986401 = (37724487385620657338210018281080235777388918612136360653065665555023587753466237536131027599767206981678049 : Int) * 5581741795588875694372713007679600101339664284987094294557397814832220050917576686318194850628048554154654415235986401 := rfl
  have hBridge19 : (q11EdgeS002G017082P05LogP4 * (q11EdgeS002G017082P05LogY ^ 2)) = q11EdgeS002G017082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P05LogY ^ 2) 4 q11EdgeS002G017082P05LogP4 q11EdgeS002G017082P05LogP5 q11EdgeS002G017082P05LogP4_exact hBridge19
theorem q11EdgeS002G017082P05LogP6_exact : (q11EdgeS002G017082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G017082P05LogP6 := by
  have hBridge1 : q11EdgeS002G017082P05LogP6 = N3.frac (77973677333368023628669308093365092788062184777025066644664966035774743349112145799504537539131170203408106575606466789442136641) (1977532780225256767851602805528276752303583961932764337451050302240045450123573294860918341681891238149661542455575043559795055792124778850881) := rfl
  have hBridge2 : q11EdgeS002G017082P05LogP5 = N3.frac (37724487385620657338210018281080235777388918612136360653065665555023587753466237536131027599767206981678049) (5581741795588875694372713007679600101339664284987094294557397814832220050917576686318194850628048554154654415235986401) := rfl
  have hBridge3 : q11EdgeS002G017082P05LogY = N3.frac (45463444303) (595219258191) := rfl
  have hInt4 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45463444303 : Int) * (45463444303 : Int) * (354285965321444320592481 : Int) = (2066924767891983155809 : Int) * 595219258191 * 595219258191 := rfl
  have hBridge8 : (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) = N3.frac (2066924767891983155809) (354285965321444320592481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P05LogY ^ 2) = (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) := pow_two q11EdgeS002G017082P05LogY
  have hBridge10 : (q11EdgeS002G017082P05LogY ^ 2) = N3.frac (2066924767891983155809) (354285965321444320592481) := hBridge9.trans hBridge8
  have hInt11 : (5581741795588875694372713007679600101339664284987094294557397814832220050917576686318194850628048554154654415235986401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1977532780225256767851602805528276752303583961932764337451050302240045450123573294860918341681891238149661542455575043559795055792124778850881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37724487385620657338210018281080235777388918612136360653065665555023587753466237536131027599767206981678049 : Int) * (2066924767891983155809 : Int) * (1977532780225256767851602805528276752303583961932764337451050302240045450123573294860918341681891238149661542455575043559795055792124778850881 : Int) = (77973677333368023628669308093365092788062184777025066644664966035774743349112145799504537539131170203408106575606466789442136641 : Int) * 5581741795588875694372713007679600101339664284987094294557397814832220050917576686318194850628048554154654415235986401 * 354285965321444320592481 := rfl
  have hBridge15 : (q11EdgeS002G017082P05LogP5 * (q11EdgeS002G017082P05LogY ^ 2)) = N3.frac (77973677333368023628669308093365092788062184777025066644664966035774743349112145799504537539131170203408106575606466789442136641) (1977532780225256767851602805528276752303583961932764337451050302240045450123573294860918341681891238149661542455575043559795055792124778850881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1977532780225256767851602805528276752303583961932764337451050302240045450123573294860918341681891238149661542455575043559795055792124778850881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1977532780225256767851602805528276752303583961932764337451050302240045450123573294860918341681891238149661542455575043559795055792124778850881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77973677333368023628669308093365092788062184777025066644664966035774743349112145799504537539131170203408106575606466789442136641 : Int) * 1977532780225256767851602805528276752303583961932764337451050302240045450123573294860918341681891238149661542455575043559795055792124778850881 = (77973677333368023628669308093365092788062184777025066644664966035774743349112145799504537539131170203408106575606466789442136641 : Int) * 1977532780225256767851602805528276752303583961932764337451050302240045450123573294860918341681891238149661542455575043559795055792124778850881 := rfl
  have hBridge19 : (q11EdgeS002G017082P05LogP5 * (q11EdgeS002G017082P05LogY ^ 2)) = q11EdgeS002G017082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P05LogY ^ 2) 5 q11EdgeS002G017082P05LogP5 q11EdgeS002G017082P05LogP6 q11EdgeS002G017082P05LogP5_exact hBridge19
def q11EdgeS002G017082P05LogPositive : QI := ⟨((930414772593 : Rat) / 1099511627776), ((930414772595 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G017082P05LogPositive_exact : logPos q11EdgeS002G017082P05LogArgument q11EdgeS002G017082P05LogK = q11EdgeS002G017082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G017082P05LogArgument q11EdgeS002G017082P05LogK q11EdgeS002G017082P05LogDown q11EdgeS002G017082P05LogUp q11EdgeS002G017082P05LogY q11EdgeS002G017082P05LogH0 q11EdgeS002G017082P05LogP6 q11EdgeS002G017082P05LogPositive
    q11EdgeS002G017082P05LogDown_exact q11EdgeS002G017082P05LogUp_exact q11EdgeS002G017082P05LogY_exact q11EdgeS002G017082P05LogH0_exact q11EdgeS002G017082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P05LogDown = N3.frac (320341351247) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G017082P05LogUp = N3.frac (1281365404989) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G017082P05LogY = N3.frac (45463444303) (595219258191) := rfl
  have hBridge7 : q11EdgeS002G017082P05LogH0 = N3.frac (717721451309036432421392596536597431361702010260945392551755669982703249326752090523996866799520905409797093195134618244) (716323530433905714111164835985548679671923583240010434468199386236801573201089008077501672497266231116513983288618254795) := rfl
  have hBridge8 : q11EdgeS002G017082P05LogP6 = N3.frac (77973677333368023628669308093365092788062184777025066644664966035774743349112145799504537539131170203408106575606466789442136641) (1977532780225256767851602805528276752303583961932764337451050302240045450123573294860918341681891238149661542455575043559795055792124778850881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (320341351247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320341351246 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G017082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (595219258191 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595219258190 rfl
  have hInt15 : (0 : Int) * 595219258191 ≤ (45463444303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45463444303 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G017082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (716323530433905714111164835985548679671923583240010434468199386236801573201089008077501672497266231116513983288618254795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (426369560409627571508083654586242467510441836466157651115261256255350527465213984661254552540384632560605814822929928272460928775845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45463444303 : Int) * (717721451309036432421392596536597431361702010260945392551755669982703249326752090523996866799520905409797093195134618244 : Int) * (426369560409627571508083654586242467510441836466157651115261256255350527465213984661254552540384632560605814822929928272460928775845 : Int) = (32630089226656704285987805738338148021845604790781625350401214947123078149143915915426545638686528550182441537008303027123261663932 : Int) * 595219258191 * 716323530433905714111164835985548679671923583240010434468199386236801573201089008077501672497266231116513983288618254795 := rfl
  have hBridge21 : (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogH0) = N3.frac (32630089226656704285987805738338148021845604790781625350401214947123078149143915915426545638686528550182441537008303027123261663932) (426369560409627571508083654586242467510441836466157651115261256255350527465213984661254552540384632560605814822929928272460928775845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (426369560409627571508083654586242467510441836466157651115261256255350527465213984661254552540384632560605814822929928272460928775845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (426369560409627571508083654586242467510441836466157651115261256255350527465213984661254552540384632560605814822929928272460928775845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (32630089226656704285987805738338148021845604790781625350401214947123078149143915915426545638686528550182441537008303027123261663932 : Int) * (426369560409627571508083654586242467510441836466157651115261256255350527465213984661254552540384632560605814822929928272460928775845 : Int) = (65260178453313408571975611476676296043691209581563250700802429894246156298287831830853091277373057100364883074016606054246523327864 : Int) * 1 * 426369560409627571508083654586242467510441836466157651115261256255350527465213984661254552540384632560605814822929928272460928775845 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogH0)) = N3.frac (65260178453313408571975611476676296043691209581563250700802429894246156298287831830853091277373057100364883074016606054246523327864) (426369560409627571508083654586242467510441836466157651115261256255350527465213984661254552540384632560605814822929928272460928775845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1977532780225256767851602805528276752303583961932764337451050302240045450123573294860918341681891238149661542455575043559795055792124778850881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1177065594494063167243133318676915322380689896252304771555633760673146198436677985849333527852921178069384062738128229999993725060577968767331314226816271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45463444303 : Int) * (77973677333368023628669308093365092788062184777025066644664966035774743349112145799504537539131170203408106575606466789442136641 : Int) * (1177065594494063167243133318676915322380689896252304771555633760673146198436677985849333527852921178069384062738128229999993725060577968767331314226816271 : Int) = (3544951936545670705643195042508251019814492120910773591434588775462831749706479725056589947406062639553857634078772661328421807619419006223 : Int) * 595219258191 * 1977532780225256767851602805528276752303583961932764337451050302240045450123573294860918341681891238149661542455575043559795055792124778850881 := rfl
  have hBridge31 : (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogP6) = N3.frac (3544951936545670705643195042508251019814492120910773591434588775462831749706479725056589947406062639553857634078772661328421807619419006223) (1177065594494063167243133318676915322380689896252304771555633760673146198436677985849333527852921178069384062738128229999993725060577968767331314226816271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (595219258191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (45463444303 : Int) * (45463444303 : Int) * (354285965321444320592481 : Int) = (2066924767891983155809 : Int) * 595219258191 * 595219258191 := rfl
  have hBridge36 : (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) = N3.frac (2066924767891983155809) (354285965321444320592481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G017082P05LogY ^ 2) = (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogY) := pow_two q11EdgeS002G017082P05LogY
  have hBridge38 : (q11EdgeS002G017082P05LogY ^ 2) = N3.frac (2066924767891983155809) (354285965321444320592481) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 354285965321444320592481 - (2066924767891983155809 : Int) * 1) * (354285965321444320592481 : Int) = (352219040553552337436672 : Int) * 1 * 354285965321444320592481 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G017082P05LogY ^ 2)) = N3.frac (352219040553552337436672) (354285965321444320592481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1177065594494063167243133318676915322380689896252304771555633760673146198436677985849333527852921178069384062738128229999993725060577968767331314226816271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (354285965321444320592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1170198525886121273537955157785858166808199001328433986615106201242236957720518074774416493259844430118450935961620497589002691873439573447674864338993152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (352219040553552337436672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3544951936545670705643195042508251019814492120910773591434588775462831749706479725056589947406062639553857634078772661328421807619419006223 : Int) * 354285965321444320592481 * (1170198525886121273537955157785858166808199001328433986615106201242236957720518074774416493259844430118450935961620497589002691873439573447674864338993152 : Int) = (3544951936545670705643195042508251019814492120910773591434588775462831749706479725056589947406062639553857634078772661328421807619419006223 : Int) * 1177065594494063167243133318676915322380689896252304771555633760673146198436677985849333527852921178069384062738128229999993725060577968767331314226816271 * (352219040553552337436672 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogP6) / ((1 : Rat) - (q11EdgeS002G017082P05LogY ^ 2))) = N3.frac (3544951936545670705643195042508251019814492120910773591434588775462831749706479725056589947406062639553857634078772661328421807619419006223) (1170198525886121273537955157785858166808199001328433986615106201242236957720518074774416493259844430118450935961620497589002691873439573447674864338993152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1170198525886121273537955157785858166808199001328433986615106201242236957720518074774416493259844430118450935961620497589002691873439573447674864338993152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (585099262943060636768977578892929083404099500664216993307553100621118478860259037387208246629922215059225467980810248794501345936719786723837432169496576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (3544951936545670705643195042508251019814492120910773591434588775462831749706479725056589947406062639553857634078772661328421807619419006223 : Int) * (585099262943060636768977578892929083404099500664216993307553100621118478860259037387208246629922215059225467980810248794501345936719786723837432169496576 : Int) = (3544951936545670705643195042508251019814492120910773591434588775462831749706479725056589947406062639553857634078772661328421807619419006223 : Int) * 1 * 1170198525886121273537955157785858166808199001328433986615106201242236957720518074774416493259844430118450935961620497589002691873439573447674864338993152 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogP6) / ((1 : Rat) - (q11EdgeS002G017082P05LogY ^ 2)))) = N3.frac (3544951936545670705643195042508251019814492120910773591434588775462831749706479725056589947406062639553857634078772661328421807619419006223) (585099262943060636768977578892929083404099500664216993307553100621118478860259037387208246629922215059225467980810248794501345936719786723837432169496576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G017082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G017082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G017082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G017082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1281365404989 : Int) * 274877906944 - (320341351247 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G017082P05LogUp - q11EdgeS002G017082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1281365404988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (320341351247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1281365404988 : Int) = (1 : Int) * 1099511627776 * (320341351247 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G017082P05LogUp - q11EdgeS002G017082P05LogDown) / q11EdgeS002G017082P05LogDown) = N3.frac (1) (1281365404988) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (426369560409627571508083654586242467510441836466157651115261256255350527465213984661254552540384632560605814822929928272460928775845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (585099262943060636768977578892929083404099500664216993307553100621118478860259037387208246629922215059225467980810248794501345936719786723837432169496576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (225263216233078345156056367873777697110578307755723542423407943739130614361199729394075174952520052797801805172611945785883018185637117888677411385256181760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((65260178453313408571975611476676296043691209581563250700802429894246156298287831830853091277373057100364883074016606054246523327864 : Int) * 585099262943060636768977578892929083404099500664216993307553100621118478860259037387208246629922215059225467980810248794501345936719786723837432169496576 - (3544951936545670705643195042508251019814492120910773591434588775462831749706479725056589947406062639553857634078772661328421807619419006223 : Int) * 426369560409627571508083654586242467510441836466157651115261256255350527465213984661254552540384632560605814822929928272460928775845) * (225263216233078345156056367873777697110578307755723542423407943739130614361199729394075174952520052797801805172611945785883018185637117888677411385256181760 : Int) = (34478816161768122059576924114397496226595586489591358286540174096415012705819919474940274249005413275763480894469046910264482947092420295220174902872147057 : Int) * 426369560409627571508083654586242467510441836466157651115261256255350527465213984661254552540384632560605814822929928272460928775845 * 585099262943060636768977578892929083404099500664216993307553100621118478860259037387208246629922215059225467980810248794501345936719786723837432169496576 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogP6) / ((1 : Rat) - (q11EdgeS002G017082P05LogY ^ 2))))) = N3.frac (34478816161768122059576924114397496226595586489591358286540174096415012705819919474940274249005413275763480894469046910264482947092420295220174902872147057) (225263216233078345156056367873777697110578307755723542423407943739130614361199729394075174952520052797801805172611945785883018185637117888677411385256181760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G017082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (225263216233078345156056367873777697110578307755723542423407943739130614361199729394075174952520052797801805172611945785883018185637117888677411385256181760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (21482774375255426898580204760911721907670813346454958193150324224389134822959874095351712699176793365268879430066294268215467279971801556461087358976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((34478816161768122059576924114397496226595586489591358286540174096415012705819919474940274249005413275763480894469046910264482947092420295220174902872147057 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 225263216233078345156056367873777697110578307755723542423407943739130614361199729394075174952520052797801805172611945785883018185637117888677411385256181760) * (21482774375255426898580204760911721907670813346454958193150324224389134822959874095351712699176793365268879430066294268215467279971801556461087358976000000000000000000000 : Int) = (18178880632170837501283997211070958040834686249628042028143179521921018675096152602221095728898374131332222137120889539802696980428905573998154683658403577854853447667617 : Int) * 225263216233078345156056367873777697110578307755723542423407943739130614361199729394075174952520052797801805172611945785883018185637117888677411385256181760 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogP6) / ((1 : Rat) - (q11EdgeS002G017082P05LogY ^ 2))))) + ((q11EdgeS002G017082P05LogK : Rat) * L2.lo)) = N3.frac (18178880632170837501283997211070958040834686249628042028143179521921018675096152602221095728898374131332222137120889539802696980428905573998154683658403577854853447667617) (21482774375255426898580204760911721907670813346454958193150324224389134822959874095351712699176793365268879430066294268215467279971801556461087358976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (426369560409627571508083654586242467510441836466157651115261256255350527465213984661254552540384632560605814822929928272460928775845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (585099262943060636768977578892929083404099500664216993307553100621118478860259037387208246629922215059225467980810248794501345936719786723837432169496576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (225263216233078345156056367873777697110578307755723542423407943739130614361199729394075174952520052797801805172611945785883018185637117888677411385256181760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((65260178453313408571975611476676296043691209581563250700802429894246156298287831830853091277373057100364883074016606054246523327864 : Int) * 585099262943060636768977578892929083404099500664216993307553100621118478860259037387208246629922215059225467980810248794501345936719786723837432169496576 + (3544951936545670705643195042508251019814492120910773591434588775462831749706479725056589947406062639553857634078772661328421807619419006223 : Int) * 426369560409627571508083654586242467510441836466157651115261256255350527465213984661254552540384632560605814822929928272460928775845) * (225263216233078345156056367873777697110578307755723542423407943739130614361199729394075174952520052797801805172611945785883018185637117888677411385256181760 : Int) = (34478816161770851672568064280840841486778317842876615445473275392080417339177025855387548238393706850022983562701503380642723602041643180012041855506938767 : Int) * 426369560409627571508083654586242467510441836466157651115261256255350527465213984661254552540384632560605814822929928272460928775845 * 585099262943060636768977578892929083404099500664216993307553100621118478860259037387208246629922215059225467980810248794501345936719786723837432169496576 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogP6) / ((1 : Rat) - (q11EdgeS002G017082P05LogY ^ 2))))) = N3.frac (34478816161770851672568064280840841486778317842876615445473275392080417339177025855387548238393706850022983562701503380642723602041643180012041855506938767) (225263216233078345156056367873777697110578307755723542423407943739130614361199729394075174952520052797801805172611945785883018185637117888677411385256181760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (225263216233078345156056367873777697110578307755723542423407943739130614361199729394075174952520052797801805172611945785883018185637117888677411385256181760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1281365404988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (225263216233078345156056367873777697110578307755723542423407943739130614361199729394075174952520052797801805172611945785883018185637117888677411385256181760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((34478816161770851672568064280840841486778317842876615445473275392080417339177025855387548238393706850022983562701503380642723602041643180012041855506938767 : Int) * 1281365404988 + (1 : Int) * 225263216233078345156056367873777697110578307755723542423407943739130614361199729394075174952520052797801805172611945785883018185637117888677411385256181760) * (225263216233078345156056367873777697110578307755723542423407943739130614361199729394075174952520052797801805172611945785883018185637117888677411385256181760 : Int) = (34478816161946651031093111972024885073602004736587049707181978815023158941299836025673574847202852508406221871447946137053467545033308344798925656124390287 : Int) * 225263216233078345156056367873777697110578307755723542423407943739130614361199729394075174952520052797801805172611945785883018185637117888677411385256181760 * 1281365404988 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogP6) / ((1 : Rat) - (q11EdgeS002G017082P05LogY ^ 2))))) + ((q11EdgeS002G017082P05LogUp - q11EdgeS002G017082P05LogDown) / q11EdgeS002G017082P05LogDown)) = N3.frac (34478816161946651031093111972024885073602004736587049707181978815023158941299836025673574847202852508406221871447946137053467545033308344798925656124390287) (225263216233078345156056367873777697110578307755723542423407943739130614361199729394075174952520052797801805172611945785883018185637117888677411385256181760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G017082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (225263216233078345156056367873777697110578307755723542423407943739130614361199729394075174952520052797801805172611945785883018185637117888677411385256181760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (21482774375255426898580204760911721907670813346454958193150324224389134822959874095351712699176793365268879430066294268215467279971801556461087358976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((34478816161946651031093111972024885073602004736587049707181978815023158941299836025673574847202852508406221871447946137053467545033308344798925656124390287 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 225263216233078345156056367873777697110578307755723542423407943739130614361199729394075174952520052797801805172611945785883018185637117888677411385256181760) * (21482774375255426898580204760911721907670813346454958193150324224389134822959874095351712699176793365268879430066294268215467279971801556461087358976000000000000000000000 : Int) = (18178880632187863350792421118719089143602866583229942998387814438833466583297687302087622448235707711543557906004730032011825017224855509469177649226743912545774984245343 : Int) * 225263216233078345156056367873777697110578307755723542423407943739130614361199729394075174952520052797801805172611945785883018185637117888677411385256181760 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogP6) / ((1 : Rat) - (q11EdgeS002G017082P05LogY ^ 2))))) + ((q11EdgeS002G017082P05LogUp - q11EdgeS002G017082P05LogDown) / q11EdgeS002G017082P05LogDown)) + ((q11EdgeS002G017082P05LogK : Rat) * L2.hi)) = N3.frac (18178880632187863350792421118719089143602866583229942998387814438833466583297687302087622448235707711543557906004730032011825017224855509469177649226743912545774984245343) (21482774375255426898580204760911721907670813346454958193150324224389134822959874095351712699176793365268879430066294268215467279971801556461087358976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (21482774375255426898580204760911721907670813346454958193150324224389134822959874095351712699176793365268879430066294268215467279971801556461087358976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (930414772593 : Int) * 21482774375255426898580204760911721907670813346454958193150324224389134822959874095351712699176793365268879430066294268215467279971801556461087358976000000000000000000000 ≤ (18178880632170837501283997211070958040834686249628042028143179521921018675096152602221095728898374131332222137120889539802696980428905573998154683658403577854853447667617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3751789422315776409417649644345814005533914902166635440332737318837049392439828569726127171345926199944103525641561606069973701644631694327667283964260506947198272929792 rfl
  have hInt114 : (18178880632170837501283997211070958040834686249628042028143179521921018675096152602221095728898374131332222137120889539802696980428905573998154683658403577854853447667617 : Int) * 1099511627776 < ((930414772593 : Int)+1) * 21482774375255426898580204760911721907670813346454958193150324224389134822959874095351712699176793365268879430066294268215467279971801556461087358976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17730984952939650489162555116565907902136898444288322752817586905552085430520045525625585527830867165324775904424732662145493578327169862133420075011739493052801727070207 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogP6) / ((1 : Rat) - (q11EdgeS002G017082P05LogY ^ 2))))) + ((q11EdgeS002G017082P05LogK : Rat) * L2.lo))) = N3.frac (930414772593) 1099511627776 := root129_rdn_cert (930414772593 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (21482774375255426898580204760911721907670813346454958193150324224389134822959874095351712699176793365268879430066294268215467279971801556461087358976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((930414772595 : Int)-1) * 21482774375255426898580204760911721907670813346454958193150324224389134822959874095351712699176793365268879430066294268215467279971801556461087358976000000000000000000000 < (18178880632187863350792421118719089143602866583229942998387814438833466583297687302087622448235707711543557906004730032011825017224855509469177649226743912545774984245343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 989134554336729633268769532329990273999946517343955672434524717923553081072357588363155297840786167439214346774681280968643535619452289791262291760041039017836877447167 rfl
  have hInt118 : (18178880632187863350792421118719089143602866583229942998387814438833466583297687302087622448235707711543557906004730032011825017224855509469177649226743912545774984245343 : Int) * 1099511627776 ≤ (930414772595 : Int) * 21482774375255426898580204760911721907670813346454958193150324224389134822959874095351712699176793365268879430066294268215467279971801556461087358976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20493639820918697265311435228581731633670866829111002520715799506465581741887516506988557401336007197829665083291612987246823744352349266669825067215958960982163122552832 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogP6) / ((1 : Rat) - (q11EdgeS002G017082P05LogY ^ 2))))) + ((q11EdgeS002G017082P05LogUp - q11EdgeS002G017082P05LogDown) / q11EdgeS002G017082P05LogDown)) + ((q11EdgeS002G017082P05LogK : Rat) * L2.hi))) = N3.frac (930414772595) 1099511627776 := root129_rup_cert (930414772595 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G017082P05LogPositive.lo = N3.frac (930414772593) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G017082P05LogPositive.hi = N3.frac (930414772595) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (930414772593 : Int) * 1099511627776 = (930414772593 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogP6) / ((1 : Rat) - (q11EdgeS002G017082P05LogY ^ 2))))) + ((q11EdgeS002G017082P05LogK : Rat) * L2.lo))) = q11EdgeS002G017082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (930414772595 : Int) * 1099511627776 = (930414772595 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G017082P05LogY * q11EdgeS002G017082P05LogP6) / ((1 : Rat) - (q11EdgeS002G017082P05LogY ^ 2))))) + ((q11EdgeS002G017082P05LogUp - q11EdgeS002G017082P05LogDown) / q11EdgeS002G017082P05LogDown)) + ((q11EdgeS002G017082P05LogK : Rat) * L2.hi))) = q11EdgeS002G017082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G017082P05LogValue : QI := ⟨((930414772593 : Rat) / 1099511627776), ((930414772595 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G017082P05LogValue_exact : logI q11EdgeS002G017082P05LogArgument = q11EdgeS002G017082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G017082P05LogArgument q11EdgeS002G017082P05LogK q11EdgeS002G017082P05LogPositive q11EdgeS002G017082P05LogValue q11EdgeS002G017082P05LogK_exact q11EdgeS002G017082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P05LogArgument = N3.frac (57544675365177189079491577184759456834249) (24688913651909291369707167122382006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24688913651909291369707167122382006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24688913651909291369707167122382006249999 rfl
  have hInt7 : (0 : Int) * 24688913651909291369707167122382006250000 < (57544675365177189079491577184759456834249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57544675365177189079491577184759456834248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G017082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082P05LogPositive.lo = N3.frac (930414772593) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G017082P05LogPositive.hi = N3.frac (930414772595) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G017082P05LogValue.lo = N3.frac (930414772593) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G017082P05LogValue.hi = N3.frac (930414772595) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (930414772593 : Int) * 1099511627776 = (930414772593 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G017082P05LogPositive.lo = q11EdgeS002G017082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (930414772595 : Int) * 1099511627776 = (930414772595 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G017082P05LogPositive.hi = q11EdgeS002G017082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G017082P05AtanMagnitude : Rat := ((238382085909855566557 : Rat) / 26807769068750000000)
def q11EdgeS002G017082P05AtanReduced : Rat := ((26807769068750000000 : Rat) / 238382085909855566557)
def q11EdgeS002G017082P05AtanRatio : Rat := ((26807769068750000000 : Rat) / 238382085909855566557)
def q11EdgeS002G017082P05AtanDown : Rat := ((61823969895 : Rat) / 549755813888)
def q11EdgeS002G017082P05AtanUp : Rat := ((123647939791 : Rat) / 1099511627776)
def q11EdgeS002G017082P05AtanIndex : Nat := 0
theorem q11EdgeS002G017082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G017082P05AtanArgument = q11EdgeS002G017082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G017082P05AtanArgument = N3.frac (238382085909855566557) (26807769068750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26807769068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26807769068749999999 rfl
  have hInt5 : (0 : Int) * 26807769068750000000 ≤ (238382085909855566557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238382085909855566557 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G017082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G017082P05AtanMagnitude = N3.frac (238382085909855566557) (26807769068750000000) := rfl
  have hInt8 : (26807769068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26807769068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (238382085909855566557 : Int) * 26807769068750000000 = (238382085909855566557 : Int) * 26807769068750000000 := rfl
  have hBridge11 : q11EdgeS002G017082P05AtanArgument = q11EdgeS002G017082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G017082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G017082P05AtanMagnitude = q11EdgeS002G017082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G017082P05AtanMagnitude = N3.frac (238382085909855566557) (26807769068750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26807769068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26807769068749999999 rfl
  have hInt5 : (1 : Int) * 26807769068750000000 < (238382085909855566557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211574316841105566556 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G017082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (26807769068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (238382085909855566557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (238382085909855566557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 26807769068750000000 * (238382085909855566557 : Int) = (26807769068750000000 : Int) * 1 * (238382085909855566557 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G017082P05AtanMagnitude) = N3.frac (26807769068750000000) (238382085909855566557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G017082P05AtanReduced = N3.frac (26807769068750000000) (238382085909855566557) := rfl
  have hInt14 : (238382085909855566557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (238382085909855566557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (26807769068750000000 : Int) * 238382085909855566557 = (26807769068750000000 : Int) * 238382085909855566557 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G017082P05AtanMagnitude) = q11EdgeS002G017082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G017082P05AtanIndex_exact : atIdx q11EdgeS002G017082P05AtanReduced = q11EdgeS002G017082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G017082P05AtanReduced = N3.frac (26807769068750000000) (238382085909855566557) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (238382085909855566557 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238382085909855566556 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (26807769068750000000 : Int) * 8 < (1 : Int) * 238382085909855566557 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23919933359855566556 rfl
  have hBridge13 : q11EdgeS002G017082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G017082P05AtanIndex]
theorem q11EdgeS002G017082P05AtanRatio_exact : (q11EdgeS002G017082P05AtanReduced - (q11EdgeS002G017082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G017082P05AtanReduced * ((q11EdgeS002G017082P05AtanIndex : Rat) / 4)) = q11EdgeS002G017082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G017082P05AtanReduced = N3.frac (26807769068750000000) (238382085909855566557) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G017082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G017082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G017082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G017082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (238382085909855566557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (238382085909855566557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((26807769068750000000 : Int) * 1 - (0 : Int) * 238382085909855566557) * (238382085909855566557 : Int) = (26807769068750000000 : Int) * 238382085909855566557 * 1 := rfl
  have hBridge16 : (q11EdgeS002G017082P05AtanReduced - ((q11EdgeS002G017082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (26807769068750000000) (238382085909855566557) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (238382085909855566557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26807769068750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 238382085909855566557 * 1 := rfl
  have hBridge22 : (q11EdgeS002G017082P05AtanReduced * ((q11EdgeS002G017082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G017082P05AtanReduced * ((q11EdgeS002G017082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (238382085909855566557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (238382085909855566557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (26807769068750000000 : Int) * 1 * (238382085909855566557 : Int) = (26807769068750000000 : Int) * 238382085909855566557 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082P05AtanReduced - ((q11EdgeS002G017082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082P05AtanReduced * ((q11EdgeS002G017082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (26807769068750000000) (238382085909855566557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G017082P05AtanRatio = N3.frac (26807769068750000000) (238382085909855566557) := rfl
  have hInt35 : (238382085909855566557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (238382085909855566557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (26807769068750000000 : Int) * 238382085909855566557 = (26807769068750000000 : Int) * 238382085909855566557 := rfl
  have hBridge38 : ((q11EdgeS002G017082P05AtanReduced - ((q11EdgeS002G017082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G017082P05AtanReduced * ((q11EdgeS002G017082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G017082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G017082P05AtanDown_exact : rdn q11EdgeS002G017082P05AtanRatio = q11EdgeS002G017082P05AtanDown := by
  have hBridge1 : q11EdgeS002G017082P05AtanRatio = N3.frac (26807769068750000000) (238382085909855566557) := rfl
  have hInt2 : 0 < (238382085909855566557 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (123647939790 : Int) * 238382085909855566557 ≤ (26807769068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227987692363726396970 rfl
  have hInt4 : (26807769068750000000 : Int) * 1099511627776 < ((123647939790 : Int)+1) * 238382085909855566557 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10394393546129169586 rfl
  have hBridge5 : (rdn q11EdgeS002G017082P05AtanRatio) = N3.frac (123647939790) 1099511627776 := root129_rdn_cert (123647939790 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082P05AtanDown = N3.frac (61823969895) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123647939790 : Int) * 549755813888 = (61823969895 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G017082P05AtanRatio) = q11EdgeS002G017082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G017082P05AtanUp_exact : rup q11EdgeS002G017082P05AtanRatio = q11EdgeS002G017082P05AtanUp := by
  have hBridge1 : q11EdgeS002G017082P05AtanRatio = N3.frac (26807769068750000000) (238382085909855566557) := rfl
  have hInt2 : 0 < (238382085909855566557 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((123647939791 : Int)-1) * 238382085909855566557 < (26807769068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227987692363726396969 rfl
  have hInt4 : (26807769068750000000 : Int) * 1099511627776 ≤ (123647939791 : Int) * 238382085909855566557 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10394393546129169587 rfl
  have hBridge5 : (rup q11EdgeS002G017082P05AtanRatio) = N3.frac (123647939791) 1099511627776 := root129_rup_cert (123647939791 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G017082P05AtanUp = N3.frac (123647939791) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123647939791 : Int) * 1099511627776 = (123647939791 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G017082P05AtanRatio) = q11EdgeS002G017082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G017082P05AtanH0 : Rat := ((193360698309977855241752427280407054796778199419095481634787711789431518128825637546258121902214286767248242502182415273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS002G017082P05AtanH1 : Rat := ((637633457948906218186664836702447945389506866574108282999085053313520969924554984080503592298197 : Rat) / (231 * 2 ^ 312))
def q11EdgeS002G017082P05AtanH2 : Rat := ((2106722387869472447498524443720602506981891334756240024533634351142669293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G017082P05AtanH3 : Rat := ((995001347676698774456627515459570101880427864871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G017082P05AtanH4 : Rat := ((3290146174658029433642759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G017082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G017082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G017082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G017082P05AtanP1 : Rat := ((3822203253577866311025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G017082P05AtanP2 : Rat := ((14609237711661226996931659002067642036550625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G017082P05AtanP3 : Rat := ((55839475913804004164968593925631711899701404925364852884408140625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G017082P05AtanP4 : Rat := ((213429826515824564279647769107069706209783540182635808569881581065061216088448187890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G017082P05AtanP5 : Rat := ((815772177319344212078382574521592779193062277086904950759191266431005734948564014934334017656326544931640625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G017082P05AtanP6 : Rat := ((3118047070328297525977077380520867025860468324032727740826881825431802950426940367296097669105737362466196096274384203769775390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G017082P05AtanH6_exact : hsum (-q11EdgeS002G017082P05AtanDown ^ 2) 6 0 = q11EdgeS002G017082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G017082P05AtanDown = N3.frac (61823969895) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61823969895 : Int) * (61823969895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3822203253577866311025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P05AtanDown ^ 2) = (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) := pow_two q11EdgeS002G017082P05AtanDown
  have hBridge8 : (q11EdgeS002G017082P05AtanDown ^ 2) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P05AtanDown ^ 2)) = N3.frac (-3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G017082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G017082P05AtanH5_exact : hsum (-q11EdgeS002G017082P05AtanDown ^ 2) 5 1 = q11EdgeS002G017082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G017082P05AtanDown = N3.frac (61823969895) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61823969895 : Int) * (61823969895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3822203253577866311025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P05AtanDown ^ 2) = (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) := pow_two q11EdgeS002G017082P05AtanDown
  have hBridge8 : (q11EdgeS002G017082P05AtanDown ^ 2) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P05AtanDown ^ 2)) = N3.frac (-3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3822203253577866311025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P05AtanDown ^ 2)) * q11EdgeS002G017082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082P05AtanDown ^ 2)) * q11EdgeS002G017082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G017082P05AtanDown ^ 2)) * q11EdgeS002G017082P05AtanH6)) = q11EdgeS002G017082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P05AtanDown ^ 2) 5 0 q11EdgeS002G017082P05AtanH6 q11EdgeS002G017082P05AtanH5 q11EdgeS002G017082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_753c457d90983bc3 : q11EdgeS002G017082P05AtanH4 = N3.frac (3290146174658029433642759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G017082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P05AtanH4_exact : hsum (-q11EdgeS002G017082P05AtanDown ^ 2) 4 2 = q11EdgeS002G017082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G017082P05AtanDown = N3.frac (61823969895) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61823969895 : Int) * (61823969895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3822203253577866311025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P05AtanDown ^ 2) = (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) := pow_two q11EdgeS002G017082P05AtanDown
  have hBridge8 : (q11EdgeS002G017082P05AtanDown ^ 2) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P05AtanDown ^ 2)) = N3.frac (-3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P05AtanH4 = N3.frac (3290146174658029433642759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_753c457d90983bc3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3822203253577866311025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3822203253577866311025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P05AtanDown ^ 2)) * q11EdgeS002G017082P05AtanH5) = N3.frac (-3822203253577866311025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3822203253577866311025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3290146174658029433642759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082P05AtanDown ^ 2)) * q11EdgeS002G017082P05AtanH5)) = N3.frac (3290146174658029433642759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3290146174658029433642759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3290146174658029433642759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G017082P05AtanDown ^ 2)) * q11EdgeS002G017082P05AtanH5)) = q11EdgeS002G017082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P05AtanDown ^ 2) 4 1 q11EdgeS002G017082P05AtanH5 q11EdgeS002G017082P05AtanH4 q11EdgeS002G017082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_257a4a0d50d8efcb : q11EdgeS002G017082P05AtanH3 = N3.frac (995001347676698774456627515459570101880427864871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G017082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P05AtanH3_exact : hsum (-q11EdgeS002G017082P05AtanDown ^ 2) 3 3 = q11EdgeS002G017082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G017082P05AtanDown = N3.frac (61823969895) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61823969895 : Int) * (61823969895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3822203253577866311025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P05AtanDown ^ 2) = (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) := pow_two q11EdgeS002G017082P05AtanDown
  have hBridge8 : (q11EdgeS002G017082P05AtanDown ^ 2) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P05AtanDown ^ 2)) = N3.frac (-3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P05AtanH3 = N3.frac (995001347676698774456627515459570101880427864871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_257a4a0d50d8efcb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P05AtanH4 = N3.frac (3290146174658029433642759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_753c457d90983bc3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3822203253577866311025 : Int) * (3290146174658029433642759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1397289712613854544057972433267782019003679775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P05AtanDown ^ 2)) * q11EdgeS002G017082P05AtanH4) = N3.frac (-1397289712613854544057972433267782019003679775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1397289712613854544057972433267782019003679775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (995001347676698774456627515459570101880427864871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082P05AtanDown ^ 2)) * q11EdgeS002G017082P05AtanH4)) = N3.frac (995001347676698774456627515459570101880427864871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (995001347676698774456627515459570101880427864871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (995001347676698774456627515459570101880427864871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G017082P05AtanDown ^ 2)) * q11EdgeS002G017082P05AtanH4)) = q11EdgeS002G017082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P05AtanDown ^ 2) 3 2 q11EdgeS002G017082P05AtanH4 q11EdgeS002G017082P05AtanH3 q11EdgeS002G017082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_11dc532182e3d48e : q11EdgeS002G017082P05AtanH2 = N3.frac (2106722387869472447498524443720602506981891334756240024533634351142669293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G017082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P05AtanH2_exact : hsum (-q11EdgeS002G017082P05AtanDown ^ 2) 2 4 = q11EdgeS002G017082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G017082P05AtanDown = N3.frac (61823969895) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61823969895 : Int) * (61823969895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3822203253577866311025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P05AtanDown ^ 2) = (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) := pow_two q11EdgeS002G017082P05AtanDown
  have hBridge8 : (q11EdgeS002G017082P05AtanDown ^ 2) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P05AtanDown ^ 2)) = N3.frac (-3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P05AtanH2 = N3.frac (2106722387869472447498524443720602506981891334756240024533634351142669293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_11dc532182e3d48e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P05AtanH3 = N3.frac (995001347676698774456627515459570101880427864871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_257a4a0d50d8efcb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3822203253577866311025 : Int) * (995001347676698774456627515459570101880427864871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3803097388404239806276072372144266474610045734447806891284621957502775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P05AtanDown ^ 2)) * q11EdgeS002G017082P05AtanH3) = N3.frac (-3803097388404239806276072372144266474610045734447806891284621957502775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3803097388404239806276072372144266474610045734447806891284621957502775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2106722387869472447498524443720602506981891334756240024533634351142669293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082P05AtanDown ^ 2)) * q11EdgeS002G017082P05AtanH3)) = N3.frac (2106722387869472447498524443720602506981891334756240024533634351142669293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2106722387869472447498524443720602506981891334756240024533634351142669293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2106722387869472447498524443720602506981891334756240024533634351142669293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G017082P05AtanDown ^ 2)) * q11EdgeS002G017082P05AtanH3)) = q11EdgeS002G017082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P05AtanDown ^ 2) 2 3 q11EdgeS002G017082P05AtanH3 q11EdgeS002G017082P05AtanH2 q11EdgeS002G017082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_611fbd4ffe51c92a : q11EdgeS002G017082P05AtanH1 = N3.frac (637633457948906218186664836702447945389506866574108282999085053313520969924554984080503592298197) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G017082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P05AtanH1_exact : hsum (-q11EdgeS002G017082P05AtanDown ^ 2) 1 5 = q11EdgeS002G017082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G017082P05AtanDown = N3.frac (61823969895) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61823969895 : Int) * (61823969895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3822203253577866311025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P05AtanDown ^ 2) = (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) := pow_two q11EdgeS002G017082P05AtanDown
  have hBridge8 : (q11EdgeS002G017082P05AtanDown ^ 2) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P05AtanDown ^ 2)) = N3.frac (-3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P05AtanH1 = N3.frac (637633457948906218186664836702447945389506866574108282999085053313520969924554984080503592298197) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_611fbd4ffe51c92a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P05AtanH2 = N3.frac (2106722387869472447498524443720602506981891334756240024533634351142669293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_11dc532182e3d48e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3822203253577866311025 : Int) * (2106722387869472447498524443720602506981891334756240024533634351142669293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-1610464233060005844570928618787550526945951013659560987182851763085352323467768785363490971065 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P05AtanDown ^ 2)) * q11EdgeS002G017082P05AtanH2) = N3.frac (-1610464233060005844570928618787550526945951013659560987182851763085352323467768785363490971065) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-1610464233060005844570928618787550526945951013659560987182851763085352323467768785363490971065 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (637633457948906218186664836702447945389506866574108282999085053313520969924554984080503592298197 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082P05AtanDown ^ 2)) * q11EdgeS002G017082P05AtanH2)) = N3.frac (637633457948906218186664836702447945389506866574108282999085053313520969924554984080503592298197) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (637633457948906218186664836702447945389506866574108282999085053313520969924554984080503592298197 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (637633457948906218186664836702447945389506866574108282999085053313520969924554984080503592298197 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G017082P05AtanDown ^ 2)) * q11EdgeS002G017082P05AtanH2)) = q11EdgeS002G017082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P05AtanDown ^ 2) 1 4 q11EdgeS002G017082P05AtanH2 q11EdgeS002G017082P05AtanH1 q11EdgeS002G017082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1fd4c783b6ca028d : q11EdgeS002G017082P05AtanH0 = N3.frac (193360698309977855241752427280407054796778199419095481634787711789431518128825637546258121902214286767248242502182415273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G017082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P05AtanH0_exact : hsum (-q11EdgeS002G017082P05AtanDown ^ 2) 0 6 = q11EdgeS002G017082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G017082P05AtanDown = N3.frac (61823969895) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61823969895 : Int) * (61823969895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3822203253577866311025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G017082P05AtanDown ^ 2) = (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) := pow_two q11EdgeS002G017082P05AtanDown
  have hBridge8 : (q11EdgeS002G017082P05AtanDown ^ 2) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G017082P05AtanDown ^ 2)) = N3.frac (-3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G017082P05AtanH0 = N3.frac (193360698309977855241752427280407054796778199419095481634787711789431518128825637546258121902214286767248242502182415273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1fd4c783b6ca028d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G017082P05AtanH1 = N3.frac (637633457948906218186664836702447945389506866574108282999085053313520969924554984080503592298197) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_611fbd4ffe51c92a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3822203253577866311025 : Int) * (637633457948906218186664836702447945389506866574108282999085053313520969924554984080503592298197 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-812388225854138316358682333100674034654755705758239544861478106691398761112616346791382201858577510646820234049573975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G017082P05AtanDown ^ 2)) * q11EdgeS002G017082P05AtanH1) = N3.frac (-812388225854138316358682333100674034654755705758239544861478106691398761112616346791382201858577510646820234049573975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-812388225854138316358682333100674034654755705758239544861478106691398761112616346791382201858577510646820234049573975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193360698309977855241752427280407054796778199419095481634787711789431518128825637546258121902214286767248242502182415273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082P05AtanDown ^ 2)) * q11EdgeS002G017082P05AtanH1)) = N3.frac (193360698309977855241752427280407054796778199419095481634787711789431518128825637546258121902214286767248242502182415273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193360698309977855241752427280407054796778199419095481634787711789431518128825637546258121902214286767248242502182415273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193360698309977855241752427280407054796778199419095481634787711789431518128825637546258121902214286767248242502182415273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G017082P05AtanDown ^ 2)) * q11EdgeS002G017082P05AtanH1)) = q11EdgeS002G017082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G017082P05AtanDown ^ 2) 0 5 q11EdgeS002G017082P05AtanH1 q11EdgeS002G017082P05AtanH0 q11EdgeS002G017082P05AtanH1_exact hBridge33
theorem q11EdgeS002G017082P05AtanP0_exact : (q11EdgeS002G017082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G017082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G017082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G017082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c9b2db932e82ccaa : q11EdgeS002G017082P05AtanP1 = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G017082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P05AtanP1_exact : (q11EdgeS002G017082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G017082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G017082P05AtanP1 = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c9b2db932e82ccaa
  have hBridge2 : q11EdgeS002G017082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G017082P05AtanDown = N3.frac (61823969895) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61823969895 : Int) * (61823969895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3822203253577866311025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P05AtanDown ^ 2) = (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) := pow_two q11EdgeS002G017082P05AtanDown
  have hBridge10 : (q11EdgeS002G017082P05AtanDown ^ 2) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3822203253577866311025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3822203253577866311025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P05AtanP0 * (q11EdgeS002G017082P05AtanDown ^ 2)) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3822203253577866311025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3822203253577866311025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P05AtanP0 * (q11EdgeS002G017082P05AtanDown ^ 2)) = q11EdgeS002G017082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P05AtanDown ^ 2) 0 q11EdgeS002G017082P05AtanP0 q11EdgeS002G017082P05AtanP1 q11EdgeS002G017082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c1fbf65c1f26016f : q11EdgeS002G017082P05AtanP2 = N3.frac (14609237711661226996931659002067642036550625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G017082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P05AtanP2_exact : (q11EdgeS002G017082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G017082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G017082P05AtanP2 = N3.frac (14609237711661226996931659002067642036550625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c1fbf65c1f26016f
  have hBridge2 : q11EdgeS002G017082P05AtanP1 = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c9b2db932e82ccaa
  have hBridge3 : q11EdgeS002G017082P05AtanDown = N3.frac (61823969895) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61823969895 : Int) * (61823969895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3822203253577866311025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P05AtanDown ^ 2) = (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) := pow_two q11EdgeS002G017082P05AtanDown
  have hBridge10 : (q11EdgeS002G017082P05AtanDown ^ 2) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3822203253577866311025 : Int) * (3822203253577866311025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (14609237711661226996931659002067642036550625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P05AtanP1 * (q11EdgeS002G017082P05AtanDown ^ 2)) = N3.frac (14609237711661226996931659002067642036550625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14609237711661226996931659002067642036550625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (14609237711661226996931659002067642036550625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P05AtanP1 * (q11EdgeS002G017082P05AtanDown ^ 2)) = q11EdgeS002G017082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P05AtanDown ^ 2) 1 q11EdgeS002G017082P05AtanP1 q11EdgeS002G017082P05AtanP2 q11EdgeS002G017082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_40b3b6d717ef1022 : q11EdgeS002G017082P05AtanP3 = N3.frac (55839475913804004164968593925631711899701404925364852884408140625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G017082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P05AtanP3_exact : (q11EdgeS002G017082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G017082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G017082P05AtanP3 = N3.frac (55839475913804004164968593925631711899701404925364852884408140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_40b3b6d717ef1022
  have hBridge2 : q11EdgeS002G017082P05AtanP2 = N3.frac (14609237711661226996931659002067642036550625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c1fbf65c1f26016f
  have hBridge3 : q11EdgeS002G017082P05AtanDown = N3.frac (61823969895) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61823969895 : Int) * (61823969895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3822203253577866311025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P05AtanDown ^ 2) = (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) := pow_two q11EdgeS002G017082P05AtanDown
  have hBridge10 : (q11EdgeS002G017082P05AtanDown ^ 2) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14609237711661226996931659002067642036550625 : Int) * (3822203253577866311025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (55839475913804004164968593925631711899701404925364852884408140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P05AtanP2 * (q11EdgeS002G017082P05AtanDown ^ 2)) = N3.frac (55839475913804004164968593925631711899701404925364852884408140625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55839475913804004164968593925631711899701404925364852884408140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (55839475913804004164968593925631711899701404925364852884408140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P05AtanP2 * (q11EdgeS002G017082P05AtanDown ^ 2)) = q11EdgeS002G017082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P05AtanDown ^ 2) 2 q11EdgeS002G017082P05AtanP2 q11EdgeS002G017082P05AtanP3 q11EdgeS002G017082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8665d5b2282aa61a : q11EdgeS002G017082P05AtanP4 = N3.frac (213429826515824564279647769107069706209783540182635808569881581065061216088448187890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G017082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P05AtanP4_exact : (q11EdgeS002G017082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G017082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G017082P05AtanP4 = N3.frac (213429826515824564279647769107069706209783540182635808569881581065061216088448187890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8665d5b2282aa61a
  have hBridge2 : q11EdgeS002G017082P05AtanP3 = N3.frac (55839475913804004164968593925631711899701404925364852884408140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_40b3b6d717ef1022
  have hBridge3 : q11EdgeS002G017082P05AtanDown = N3.frac (61823969895) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61823969895 : Int) * (61823969895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3822203253577866311025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P05AtanDown ^ 2) = (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) := pow_two q11EdgeS002G017082P05AtanDown
  have hBridge10 : (q11EdgeS002G017082P05AtanDown ^ 2) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55839475913804004164968593925631711899701404925364852884408140625 : Int) * (3822203253577866311025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (213429826515824564279647769107069706209783540182635808569881581065061216088448187890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P05AtanP3 * (q11EdgeS002G017082P05AtanDown ^ 2)) = N3.frac (213429826515824564279647769107069706209783540182635808569881581065061216088448187890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (213429826515824564279647769107069706209783540182635808569881581065061216088448187890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (213429826515824564279647769107069706209783540182635808569881581065061216088448187890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P05AtanP3 * (q11EdgeS002G017082P05AtanDown ^ 2)) = q11EdgeS002G017082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P05AtanDown ^ 2) 3 q11EdgeS002G017082P05AtanP3 q11EdgeS002G017082P05AtanP4 q11EdgeS002G017082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8bbf9d17d20206d7 : q11EdgeS002G017082P05AtanP5 = N3.frac (815772177319344212078382574521592779193062277086904950759191266431005734948564014934334017656326544931640625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G017082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P05AtanP5_exact : (q11EdgeS002G017082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G017082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G017082P05AtanP5 = N3.frac (815772177319344212078382574521592779193062277086904950759191266431005734948564014934334017656326544931640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8bbf9d17d20206d7
  have hBridge2 : q11EdgeS002G017082P05AtanP4 = N3.frac (213429826515824564279647769107069706209783540182635808569881581065061216088448187890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8665d5b2282aa61a
  have hBridge3 : q11EdgeS002G017082P05AtanDown = N3.frac (61823969895) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61823969895 : Int) * (61823969895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3822203253577866311025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P05AtanDown ^ 2) = (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) := pow_two q11EdgeS002G017082P05AtanDown
  have hBridge10 : (q11EdgeS002G017082P05AtanDown ^ 2) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (213429826515824564279647769107069706209783540182635808569881581065061216088448187890625 : Int) * (3822203253577866311025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (815772177319344212078382574521592779193062277086904950759191266431005734948564014934334017656326544931640625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P05AtanP4 * (q11EdgeS002G017082P05AtanDown ^ 2)) = N3.frac (815772177319344212078382574521592779193062277086904950759191266431005734948564014934334017656326544931640625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (815772177319344212078382574521592779193062277086904950759191266431005734948564014934334017656326544931640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (815772177319344212078382574521592779193062277086904950759191266431005734948564014934334017656326544931640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P05AtanP4 * (q11EdgeS002G017082P05AtanDown ^ 2)) = q11EdgeS002G017082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P05AtanDown ^ 2) 4 q11EdgeS002G017082P05AtanP4 q11EdgeS002G017082P05AtanP5 q11EdgeS002G017082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_41129adf54ba2cf0 : q11EdgeS002G017082P05AtanP6 = N3.frac (3118047070328297525977077380520867025860468324032727740826881825431802950426940367296097669105737362466196096274384203769775390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G017082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P05AtanP6_exact : (q11EdgeS002G017082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G017082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G017082P05AtanP6 = N3.frac (3118047070328297525977077380520867025860468324032727740826881825431802950426940367296097669105737362466196096274384203769775390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_41129adf54ba2cf0
  have hBridge2 : q11EdgeS002G017082P05AtanP5 = N3.frac (815772177319344212078382574521592779193062277086904950759191266431005734948564014934334017656326544931640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8bbf9d17d20206d7
  have hBridge3 : q11EdgeS002G017082P05AtanDown = N3.frac (61823969895) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61823969895 : Int) * (61823969895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3822203253577866311025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G017082P05AtanDown ^ 2) = (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanDown) := pow_two q11EdgeS002G017082P05AtanDown
  have hBridge10 : (q11EdgeS002G017082P05AtanDown ^ 2) = N3.frac (3822203253577866311025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (815772177319344212078382574521592779193062277086904950759191266431005734948564014934334017656326544931640625 : Int) * (3822203253577866311025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3118047070328297525977077380520867025860468324032727740826881825431802950426940367296097669105737362466196096274384203769775390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G017082P05AtanP5 * (q11EdgeS002G017082P05AtanDown ^ 2)) = N3.frac (3118047070328297525977077380520867025860468324032727740826881825431802950426940367296097669105737362466196096274384203769775390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3118047070328297525977077380520867025860468324032727740826881825431802950426940367296097669105737362466196096274384203769775390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3118047070328297525977077380520867025860468324032727740826881825431802950426940367296097669105737362466196096274384203769775390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G017082P05AtanP5 * (q11EdgeS002G017082P05AtanDown ^ 2)) = q11EdgeS002G017082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G017082P05AtanDown ^ 2) 5 q11EdgeS002G017082P05AtanP5 q11EdgeS002G017082P05AtanP6 q11EdgeS002G017082P05AtanP5_exact hBridge19
def q11EdgeS002G017082P05AtanSeries : QI := ⟨((46968653377223454220735557150208178633877577529520419837114921016208994223838431395128645921716127554333965496064721381276479342771434014695421882603134245 : Rat) / (1001 * 2 ^ 507)), ((46968653377634594702064039911343876749462898398482547710889548131594961344994860063597475659465754274450428793851111732068643374553470446349484093734920923 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS002G017082P05AtanShifted : QI := ⟨((46968653377223454220735557150208178633877577529520419837114921016208994223838431395128645921716127554333965496064721381276479342771434014695421882603134245 : Rat) / (1001 * 2 ^ 507)), ((46968653377634594702064039911343876749462898398482547710889548131594961344994860063597475659465754274450428793851111732068643374553470446349484093734920923 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS002G017082P05AtanPositive : QI := ⟨((58349965435527969590870577595302233316938280686063027587692116021514843192273562563741745860587007453818166608924763855196644346308286268521130972787127361231190781608469 : Rat) / (95462799072265625 * 2 ^ 507)), ((58349965435567179002818357033338034483776981048872948947197835843040702657671493133440645787066186590757871642201708739499671315941533311705927034719246987868238014037483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G017082P05AtanValue : QI := ⟨((801989104505 : Rat) / 549755813888), ((400994552253 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_f73d6f74c8a1e7e6 : q11EdgeS002G017082P05AtanSeries.lo = N3.frac (46968653377223454220735557150208178633877577529520419837114921016208994223838431395128645921716127554333965496064721381276479342771434014695421882603134245) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G017082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a892680770836850 : q11EdgeS002G017082P05AtanSeries.hi = N3.frac (46968653377634594702064039911343876749462898398482547710889548131594961344994860063597475659465754274450428793851111732068643374553470446349484093734920923) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G017082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P05AtanSeries_exact : atser q11EdgeS002G017082P05AtanRatio = q11EdgeS002G017082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G017082P05AtanRatio q11EdgeS002G017082P05AtanDown q11EdgeS002G017082P05AtanUp q11EdgeS002G017082P05AtanH0 q11EdgeS002G017082P05AtanP6 q11EdgeS002G017082P05AtanSeries
    q11EdgeS002G017082P05AtanDown_exact q11EdgeS002G017082P05AtanUp_exact q11EdgeS002G017082P05AtanH0_exact q11EdgeS002G017082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P05AtanDown = N3.frac (61823969895) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G017082P05AtanUp = N3.frac (123647939791) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G017082P05AtanH0 = N3.frac (193360698309977855241752427280407054796778199419095481634787711789431518128825637546258121902214286767248242502182415273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1fd4c783b6ca028d
  have hBridge7 : q11EdgeS002G017082P05AtanP6 = N3.frac (3118047070328297525977077380520867025860468324032727740826881825431802950426940367296097669105737362466196096274384203769775390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_41129adf54ba2cf0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (61823969895 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61823969895 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G017082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (61823969895 : Int) * (193360698309977855241752427280407054796778199419095481634787711789431518128825637546258121902214286767248242502182415273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (11954325991192248300582770011227062479101630743878465544719640878385750755960662947364043798381736198937252216446585113636340206335 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanH0) = N3.frac (11954325991192248300582770011227062479101630743878465544719640878385750755960662947364043798381736198937252216446585113636340206335) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (61823969895 : Int) * (3118047070328297525977077380520867025860468324032727740826881825431802950426940367296097669105737362466196096274384203769775390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (192770048207169614012609812433407542426095780135600464843612504382218430982767338664674184845772778268886810411234050673526139260911865234375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanP6) = N3.frac (192770048207169614012609812433407542426095780135600464843612504382218430982767338664674184845772778268886810411234050673526139260911865234375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (192770048207169614012609812433407542426095780135600464843612504382218430982767338664674184845772778268886810411234050673526139260911865234375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (192770048207169614012609812433407542426095780135600464843612504382218430982767338664674184845772778268886810411234050673526139260911865234375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanP6) / (13 : Rat)) = N3.frac (192770048207169614012609812433407542426095780135600464843612504382218430982767338664674184845772778268886810411234050673526139260911865234375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((11954325991192248300582770011227062479101630743878465544719640878385750755960662947364043798381736198937252216446585113636340206335 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (192770048207169614012609812433407542426095780135600464843612504382218430982767338664674184845772778268886810411234050673526139260911865234375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (46968653377223454220735557150208178633877577529520419837114921016208994223838431395128645921716127554333965496064721381276479342771434014695421882603134245 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanH0) - ((q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanP6) / (13 : Rat))) = N3.frac (46968653377223454220735557150208178633877577529520419837114921016208994223838431395128645921716127554333965496064721381276479342771434014695421882603134245) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((11954325991192248300582770011227062479101630743878465544719640878385750755960662947364043798381736198937252216446585113636340206335 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (192770048207169614012609812433407542426095780135600464843612504382218430982767338664674184845772778268886810411234050673526139260911865234375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (46968653377253140808159461270766120544992322291054038587255803487794910549513293033499992091870487378800214503918129950079809386575157040141602309849227995 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanH0) + ((q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanP6) / (13 : Rat))) = N3.frac (46968653377253140808159461270766120544992322291054038587255803487794910549513293033499992091870487378800214503918129950079809386575157040141602309849227995) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((123647939791 : Int) * 549755813888 - (61823969895 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G017082P05AtanUp - q11EdgeS002G017082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((46968653377253140808159461270766120544992322291054038587255803487794910549513293033499992091870487378800214503918129950079809386575157040141602309849227995 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (46968653377634594702064039911343876749462898398482547710889548131594961344994860063597475659465754274450428793851111732068643374553470446349484093734920923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanH0) + ((q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G017082P05AtanUp - q11EdgeS002G017082P05AtanDown)) = N3.frac (46968653377634594702064039911343876749462898398482547710889548131594961344994860063597475659465754274450428793851111732068643374553470446349484093734920923) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G017082P05AtanSeries.lo = N3.frac (46968653377223454220735557150208178633877577529520419837114921016208994223838431395128645921716127554333965496064721381276479342771434014695421882603134245) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f73d6f74c8a1e7e6
  have hBridge52 : q11EdgeS002G017082P05AtanSeries.hi = N3.frac (46968653377634594702064039911343876749462898398482547710889548131594961344994860063597475659465754274450428793851111732068643374553470446349484093734920923) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a892680770836850
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (46968653377223454220735557150208178633877577529520419837114921016208994223838431395128645921716127554333965496064721381276479342771434014695421882603134245 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (46968653377223454220735557150208178633877577529520419837114921016208994223838431395128645921716127554333965496064721381276479342771434014695421882603134245 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanH0) - ((q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanP6) / (13 : Rat))) = q11EdgeS002G017082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (46968653377634594702064039911343876749462898398482547710889548131594961344994860063597475659465754274450428793851111732068643374553470446349484093734920923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (46968653377634594702064039911343876749462898398482547710889548131594961344994860063597475659465754274450428793851111732068643374553470446349484093734920923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanH0) + ((q11EdgeS002G017082P05AtanDown * q11EdgeS002G017082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G017082P05AtanUp - q11EdgeS002G017082P05AtanDown)) = q11EdgeS002G017082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_52514d33b7ed7e21 : q11EdgeS002G017082P05AtanShifted.lo = N3.frac (46968653377223454220735557150208178633877577529520419837114921016208994223838431395128645921716127554333965496064721381276479342771434014695421882603134245) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G017082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2bfebec65aca83fe : q11EdgeS002G017082P05AtanShifted.hi = N3.frac (46968653377634594702064039911343876749462898398482547710889548131594961344994860063597475659465754274450428793851111732068643374553470446349484093734920923) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G017082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P05AtanShifted_exact : atanS q11EdgeS002G017082P05AtanReduced = q11EdgeS002G017082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G017082P05AtanReduced q11EdgeS002G017082P05AtanRatio q11EdgeS002G017082P05AtanIndex q11EdgeS002G017082P05AtanSeries q11EdgeS002G017082P05AtanShifted
    q11EdgeS002G017082P05AtanIndex_exact q11EdgeS002G017082P05AtanRatio_exact q11EdgeS002G017082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P05AtanSeries.lo = N3.frac (46968653377223454220735557150208178633877577529520419837114921016208994223838431395128645921716127554333965496064721381276479342771434014695421882603134245) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f73d6f74c8a1e7e6
  have hBridge5 : q11EdgeS002G017082P05AtanSeries.hi = N3.frac (46968653377634594702064039911343876749462898398482547710889548131594961344994860063597475659465754274450428793851111732068643374553470446349484093734920923) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a892680770836850
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (46968653377223454220735557150208178633877577529520419837114921016208994223838431395128645921716127554333965496064721381276479342771434014695421882603134245 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (46968653377223454220735557150208178633877577529520419837114921016208994223838431395128645921716127554333965496064721381276479342771434014695421882603134245 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G017082P05AtanSeries.lo) = N3.frac (46968653377223454220735557150208178633877577529520419837114921016208994223838431395128645921716127554333965496064721381276479342771434014695421882603134245) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (46968653377634594702064039911343876749462898398482547710889548131594961344994860063597475659465754274450428793851111732068643374553470446349484093734920923 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (46968653377634594702064039911343876749462898398482547710889548131594961344994860063597475659465754274450428793851111732068643374553470446349484093734920923 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G017082P05AtanSeries.hi) = N3.frac (46968653377634594702064039911343876749462898398482547710889548131594961344994860063597475659465754274450428793851111732068643374553470446349484093734920923) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G017082P05AtanShifted.lo = N3.frac (46968653377223454220735557150208178633877577529520419837114921016208994223838431395128645921716127554333965496064721381276479342771434014695421882603134245) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_52514d33b7ed7e21
  have hBridge17 : q11EdgeS002G017082P05AtanShifted.hi = N3.frac (46968653377634594702064039911343876749462898398482547710889548131594961344994860063597475659465754274450428793851111732068643374553470446349484093734920923) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2bfebec65aca83fe
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (46968653377223454220735557150208178633877577529520419837114921016208994223838431395128645921716127554333965496064721381276479342771434014695421882603134245 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (46968653377223454220735557150208178633877577529520419837114921016208994223838431395128645921716127554333965496064721381276479342771434014695421882603134245 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G017082P05AtanSeries.lo) = q11EdgeS002G017082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (46968653377634594702064039911343876749462898398482547710889548131594961344994860063597475659465754274450428793851111732068643374553470446349484093734920923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (46968653377634594702064039911343876749462898398482547710889548131594961344994860063597475659465754274450428793851111732068643374553470446349484093734920923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G017082P05AtanSeries.hi) = q11EdgeS002G017082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G017082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_21e9f86fc42aa278 : q11EdgeS002G017082P05AtanPositive.lo = N3.frac (58349965435527969590870577595302233316938280686063027587692116021514843192273562563741745860587007453818166608924763855196644346308286268521130972787127361231190781608469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G017082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_13f76fca733238a2 : q11EdgeS002G017082P05AtanPositive.hi = N3.frac (58349965435567179002818357033338034483776981048872948947197835843040702657671493133440645787066186590757871642201708739499671315941533311705927034719246987868238014037483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G017082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G017082P05AtanPositive_exact : atanP q11EdgeS002G017082P05AtanMagnitude = q11EdgeS002G017082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G017082P05AtanMagnitude q11EdgeS002G017082P05AtanReduced q11EdgeS002G017082P05AtanShifted q11EdgeS002G017082P05AtanPositive
    q11EdgeS002G017082P05AtanReduced_exact q11EdgeS002G017082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P05AtanMagnitude = N3.frac (238382085909855566557) (26807769068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26807769068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26807769068749999999 rfl
  have hInt7 : (1 : Int) * 26807769068750000000 < (238382085909855566557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211574316841105566556 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G017082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G017082P05AtanShifted.lo = N3.frac (46968653377223454220735557150208178633877577529520419837114921016208994223838431395128645921716127554333965496064721381276479342771434014695421882603134245) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_52514d33b7ed7e21
  have hBridge24 : q11EdgeS002G017082P05AtanShifted.hi = N3.frac (46968653377634594702064039911343876749462898398482547710889548131594961344994860063597475659465754274450428793851111732068643374553470446349484093734920923) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2bfebec65aca83fe
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (46968653377634594702064039911343876749462898398482547710889548131594961344994860063597475659465754274450428793851111732068643374553470446349484093734920923 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58349965435527969590870577595302233316938280686063027587692116021514843192273562563741745860587007453818166608924763855196644346308286268521130972787127361231190781608469 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082P05AtanShifted.hi) = N3.frac (58349965435527969590870577595302233316938280686063027587692116021514843192273562563741745860587007453818166608924763855196644346308286268521130972787127361231190781608469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (46968653377223454220735557150208178633877577529520419837114921016208994223838431395128645921716127554333965496064721381276479342771434014695421882603134245 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58349965435567179002818357033338034483776981048872948947197835843040702657671493133440645787066186590757871642201708739499671315941533311705927034719246987868238014037483 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082P05AtanShifted.lo) = N3.frac (58349965435567179002818357033338034483776981048872948947197835843040702657671493133440645787066186590757871642201708739499671315941533311705927034719246987868238014037483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G017082P05AtanPositive.lo = N3.frac (58349965435527969590870577595302233316938280686063027587692116021514843192273562563741745860587007453818166608924763855196644346308286268521130972787127361231190781608469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_21e9f86fc42aa278
  have hBridge46 : q11EdgeS002G017082P05AtanPositive.hi = N3.frac (58349965435567179002818357033338034483776981048872948947197835843040702657671493133440645787066186590757871642201708739499671315941533311705927034719246987868238014037483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_13f76fca733238a2
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (58349965435527969590870577595302233316938280686063027587692116021514843192273562563741745860587007453818166608924763855196644346308286268521130972787127361231190781608469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58349965435527969590870577595302233316938280686063027587692116021514843192273562563741745860587007453818166608924763855196644346308286268521130972787127361231190781608469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G017082P05AtanShifted.hi) = q11EdgeS002G017082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (58349965435567179002818357033338034483776981048872948947197835843040702657671493133440645787066186590757871642201708739499671315941533311705927034719246987868238014037483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58349965435567179002818357033338034483776981048872948947197835843040702657671493133440645787066186590757871642201708739499671315941533311705927034719246987868238014037483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G017082P05AtanShifted.lo) = q11EdgeS002G017082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G017082P05AtanValue_exact : atanI q11EdgeS002G017082P05AtanArgument = q11EdgeS002G017082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G017082P05AtanArgument q11EdgeS002G017082P05AtanMagnitude q11EdgeS002G017082P05AtanPositive q11EdgeS002G017082P05AtanValue
    q11EdgeS002G017082P05AtanMagnitude_exact q11EdgeS002G017082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P05AtanArgument = N3.frac (238382085909855566557) (26807769068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26807769068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26807769068749999999 rfl
  have hInt7 : (0 : Int) * 26807769068750000000 ≤ (238382085909855566557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238382085909855566557 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G017082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G017082P05AtanPositive.lo = N3.frac (58349965435527969590870577595302233316938280686063027587692116021514843192273562563741745860587007453818166608924763855196644346308286268521130972787127361231190781608469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_21e9f86fc42aa278
  have hBridge10 : q11EdgeS002G017082P05AtanPositive.hi = N3.frac (58349965435567179002818357033338034483776981048872948947197835843040702657671493133440645787066186590757871642201708739499671315941533311705927034719246987868238014037483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_13f76fca733238a2
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1603978209010 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (58349965435527969590870577595302233316938280686063027587692116021514843192273562563741745860587007453818166608924763855196644346308286268521130972787127361231190781608469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29901053184668780156559136059956956621056790582537172833774783460852150201921698491063923065265806145299780636063292294927363366507049695258064380606131749133473697234944 rfl
  have hInt13 : (58349965435527969590870577595302233316938280686063027587692116021514843192273562563741745860587007453818166608924763855196644346308286268521130972787127361231190781608469 : Int) * 1099511627776 < ((1603978209010 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10097286640819965105686992925936924621238847699800569527953422831435812813228194446413534972066103782776849867009066482907432456276535246714370386446668250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G017082P05AtanPositive.lo) = N3.frac (1603978209010) 1099511627776 := root129_rdn_cert (1603978209010 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1603978209012 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (58349965435567179002818357033338034483776981048872948947197835843040702657671493133440645787066186590757871642201708739499671315941533311705927034719246987868238014037483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33013917714022747517679276189162663324219559572884322220532522045659975458240285913235442456807788520857067285248108142572545724177549982864987915210503023354471207927807 rfl
  have hInt17 : (58349965435567179002818357033338034483776981048872948947197835843040702657671493133440645787066186590757871642201708739499671315941533311705927034719246987868238014037483 : Int) * 1099511627776 ≤ (1603978209012 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6984422111465997744566852796731217918076078709453420141195684246627987556909607024242015580524121407219563217824250635262250098606034959107446851842296976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G017082P05AtanPositive.hi) = N3.frac (1603978209012) 1099511627776 := root129_rup_cert (1603978209012 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G017082P05AtanValue.lo = N3.frac (801989104505) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G017082P05AtanValue.hi = N3.frac (400994552253) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1603978209010 : Int) * 549755813888 = (801989104505 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G017082P05AtanPositive.lo) = q11EdgeS002G017082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1603978209012 : Int) * 274877906944 = (400994552253 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G017082P05AtanPositive.hi) = q11EdgeS002G017082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G017082P05 : EV := ⟨⟨((-344331807977 : Rat) / 549755813888), ((-688663615951 : Rat) / 1099511627776)⟩, ⟨((930414772593 : Rat) / 2199023255552), ((930414772595 : Rat) / 2199023255552)⟩, ⟨((801989104505 : Rat) / 549755813888), ((400994552253 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G017082P05AtU_exact : edge q11EdgeS002G017082P05U q11EdgeS002G017082Y = q11EdgeS002G017082P05 := by
  refine q11Edge082_exact q11EdgeS002G017082P05U q11EdgeS002G017082Y q11EdgeS002G017082P05LogArgument q11EdgeS002G017082P05AtanArgument q11EdgeS002G017082P05LogValue q11EdgeS002G017082P05AtanValue q11EdgeS002G017082P05
    q11EdgeS002G017082P05LogArgument_exact q11EdgeS002G017082P05AtanArgument_exact q11EdgeS002G017082P05LogValue_exact q11EdgeS002G017082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G017082P05U = N3.frac (238382085909855566557) (157127062124604402500) := rfl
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
  have hInt18 : (0 : Int) * 157127062124604402500 ≤ (238382085909855566557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238382085909855566557 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G017082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62850824849841761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62850824849841760 rfl
  have hInt22 : (0 : Int) * 62850824849841761 ≤ (10723107627500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10723107627500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G017082P05LogValue.lo = N3.frac (930414772593) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G017082P05LogValue.hi = N3.frac (930414772595) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (930414772593 : Int) * (2199023255552 : Int) = (930414772593 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P05LogValue.lo) = N3.frac (930414772593) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (930414772595 : Int) * (2199023255552 : Int) = (930414772595 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P05LogValue.hi) = N3.frac (930414772595) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G017082P05AtanValue.lo = N3.frac (801989104505) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G017082P05AtanValue.hi = N3.frac (400994552253) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((930414772593 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1268608482959 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1268608482959) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (157127062124604402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (345526063688568927065661767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (238382085909855566557 : Int) * (-1268608482959 : Int) * (345526063688568927065661767680000 : Int) = (-302413536370703879516677224802163 : Int) * 157127062124604402500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P05LogValue.lo) - (1 : Rat))) = N3.frac (-302413536370703879516677224802163) (345526063688568927065661767680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079768949026777897080193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10723107627500000 : Int) * (801989104505 : Int) * (1079768949026777897080193024 : Int) = (268744233865295628496484375 : Int) * 62850824849841761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G017082Y * q11EdgeS002G017082P05AtanValue.lo) = N3.frac (268744233865295628496484375) (1079768949026777897080193024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (345526063688568927065661767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079768949026777897080193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (345526063688568927065661767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-302413536370703879516677224802163 : Int) * 1079768949026777897080193024 + (268744233865295628496484375 : Int) * 345526063688568927065661767680000) * (345526063688568927065661767680000 : Int) = (-216415381533809278397802224802163 : Int) * 345526063688568927065661767680000 * 1079768949026777897080193024 := rfl
  have hBridge57 : ((q11EdgeS002G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P05AtanValue.lo)) = N3.frac (-216415381533809278397802224802163) (345526063688568927065661767680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((930414772595 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1268608482957 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1268608482957) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (157127062124604402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (345526063688568927065661767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (238382085909855566557 : Int) * (-1268608482957 : Int) * (345526063688568927065661767680000 : Int) = (-302413536370227115344857513669049 : Int) * 157127062124604402500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P05LogValue.hi) - (1 : Rat))) = N3.frac (-302413536370227115344857513669049) (345526063688568927065661767680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62850824849841761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (539884474513388948540096512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10723107627500000 : Int) * (400994552253 : Int) * (539884474513388948540096512 : Int) = (134372116932815362804921875 : Int) * 62850824849841761 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G017082Y * q11EdgeS002G017082P05AtanValue.hi) = N3.frac (134372116932815362804921875) (539884474513388948540096512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (345526063688568927065661767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (539884474513388948540096512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (345526063688568927065661767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-302413536370227115344857513669049 : Int) * 539884474513388948540096512 + (134372116932815362804921875 : Int) * 345526063688568927065661767680000) * (345526063688568927065661767680000 : Int) = (-216415381533225283149707513669049 : Int) * 345526063688568927065661767680000 * 539884474513388948540096512 := rfl
  have hBridge77 : ((q11EdgeS002G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P05AtanValue.hi)) = N3.frac (-216415381533225283149707513669049) (345526063688568927065661767680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (345526063688568927065661767680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-688663615954 : Int) * 345526063688568927065661767680000 ≤ (-216415381533809278397802224802163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119244979505254265299769871040512 rfl
  have hInt80 : (-216415381533809278397802224802163 : Int) * 1099511627776 < ((-688663615954 : Int)+1) * 345526063688568927065661767680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226281084183314661765891896639487 rfl
  have hBridge81 : (rdn ((q11EdgeS002G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P05AtanValue.lo))) = N3.frac (-688663615954) 1099511627776 := root129_rdn_cert (-688663615954 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (345526063688568927065661767680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-688663615951 : Int)-1) * 345526063688568927065661767680000 < (-216415381533225283149707513669049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70302417974181211755129891454975 rfl
  have hInt84 : (-216415381533225283149707513669049 : Int) * 1099511627776 ≤ (-688663615951 : Int) * 345526063688568927065661767680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 275223645714387715310531876225024 rfl
  have hBridge85 : (rup ((q11EdgeS002G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P05AtanValue.hi))) = N3.frac (-688663615951) 1099511627776 := root129_rup_cert (-688663615951 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G017082P05.g.lo = N3.frac (-344331807977) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-688663615954 : Int) * 549755813888 = (-344331807977 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P05AtanValue.lo))) = q11EdgeS002G017082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G017082P05.g.hi = N3.frac (-688663615951) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-688663615951 : Int) * 1099511627776 = (-688663615951 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G017082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G017082Y * q11EdgeS002G017082P05AtanValue.hi))) = q11EdgeS002G017082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G017082P05.l.lo = N3.frac (930414772593) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (930414772593 : Int) * 2199023255552 = (930414772593 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P05LogValue.lo) = q11EdgeS002G017082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G017082P05.l.hi = N3.frac (930414772595) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (930414772595 : Int) * 2199023255552 = (930414772595 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G017082P05LogValue.hi) = q11EdgeS002G017082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G017082P05.a.lo = N3.frac (801989104505) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (801989104505 : Int) * 549755813888 = (801989104505 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G017082P05AtanValue.lo = q11EdgeS002G017082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G017082P05.a.hi = N3.frac (400994552253) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (400994552253 : Int) * 274877906944 = (400994552253 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G017082P05AtanValue.hi = q11EdgeS002G017082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G017082P05_exact : edge (q11EdgeS002G017082X - pinnedEdge 5) q11EdgeS002G017082Y = q11EdgeS002G017082P05 := by
  rw [q11EdgeS002G017082P05U_exact]
  exact q11EdgeS002G017082P05AtU_exact

end Li2Lean.P0.Q11Data
end
