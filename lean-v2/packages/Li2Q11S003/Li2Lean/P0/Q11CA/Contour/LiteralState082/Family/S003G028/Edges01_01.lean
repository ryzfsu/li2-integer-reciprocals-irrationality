/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G028.Coordinates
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
def q11EdgeS003G028082P01U : Rat := ((201500573123509262783 : Rat) / 103121528706189522500)
def q11EdgeS003G028082P01LogArgument : Rat := ((42239441837915550952643687311200148905089 : Rat) / 10634049682701469734284401688778006250000)
def q11EdgeS003G028082P01AtanArgument : Rat := ((201500573123509262783 : Rat) / 40459373065000000000)
theorem q11EdgeS003G028082P01U_exact : q11EdgeS003G028082X - pinnedEdge 1 = q11EdgeS003G028082P01U := by
  have hBridge1 : q11EdgeS003G028082X = N3.frac (480342292776660667441) (206243057412379045000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (103121528706189522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480342292776660667441 : Int) * 32 - (12 : Int) * 206243057412379045000) * (103121528706189522500 : Int) = (201500573123509262783 : Int) * 206243057412379045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G028082X - pinnedEdge 1) = N3.frac (201500573123509262783) (103121528706189522500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G028082P01U = N3.frac (201500573123509262783) (103121528706189522500) := rfl
  have hInt9 : (103121528706189522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (103121528706189522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (201500573123509262783 : Int) * 103121528706189522500 = (201500573123509262783 : Int) * 103121528706189522500 := rfl
  have hBridge12 : (q11EdgeS003G028082X - pinnedEdge 1) = q11EdgeS003G028082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G028082P01LogArgument_exact : q11EdgeS003G028082P01U ^ 2 + q11EdgeS003G028082Y ^ 2 = q11EdgeS003G028082P01LogArgument := by
  have hBridge1 : q11EdgeS003G028082P01U = N3.frac (201500573123509262783) (103121528706189522500) := rfl
  have hInt2 : (103121528706189522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (103121528706189522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10634049682701469734284401688778006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (201500573123509262783 : Int) * (201500573123509262783 : Int) * (10634049682701469734284401688778006250000 : Int) = (40602480969102703458418687311200148905089 : Int) * 103121528706189522500 * 103121528706189522500 := rfl
  have hBridge6 : (q11EdgeS003G028082P01U * q11EdgeS003G028082P01U) = N3.frac (40602480969102703458418687311200148905089) (10634049682701469734284401688778006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P01U ^ 2) = (q11EdgeS003G028082P01U * q11EdgeS003G028082P01U) := pow_two q11EdgeS003G028082P01U
  have hBridge8 : (q11EdgeS003G028082P01U ^ 2) = N3.frac (40602480969102703458418687311200148905089) (10634049682701469734284401688778006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
  have hInt10 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1701447949232235157485504270204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16183749226000000 : Int) * (16183749226000000 : Int) * (1701447949232235157485504270204481 : Int) = (261913739010055599076000000000000 : Int) * 41248611482475809 * 41248611482475809 := rfl
  have hBridge14 : (q11EdgeS003G028082Y * q11EdgeS003G028082Y) = N3.frac (261913739010055599076000000000000) (1701447949232235157485504270204481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G028082Y ^ 2) = (q11EdgeS003G028082Y * q11EdgeS003G028082Y) := pow_two q11EdgeS003G028082Y
  have hBridge16 : (q11EdgeS003G028082Y ^ 2) = N3.frac (261913739010055599076000000000000) (1701447949232235157485504270204481) := hBridge15.trans hBridge14
  have hInt17 : (10634049682701469734284401688778006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1701447949232235157485504270204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10634049682701469734284401688778006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((40602480969102703458418687311200148905089 : Int) * 1701447949232235157485504270204481 + (261913739010055599076000000000000 : Int) * 10634049682701469734284401688778006250000) * (10634049682701469734284401688778006250000 : Int) = (42239441837915550952643687311200148905089 : Int) * 10634049682701469734284401688778006250000 * 1701447949232235157485504270204481 := rfl
  have hBridge21 : ((q11EdgeS003G028082P01U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = N3.frac (42239441837915550952643687311200148905089) (10634049682701469734284401688778006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G028082P01LogArgument = N3.frac (42239441837915550952643687311200148905089) (10634049682701469734284401688778006250000) := rfl
  have hInt23 : (10634049682701469734284401688778006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10634049682701469734284401688778006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42239441837915550952643687311200148905089 : Int) * 10634049682701469734284401688778006250000 = (42239441837915550952643687311200148905089 : Int) * 10634049682701469734284401688778006250000 := rfl
  have hBridge26 : ((q11EdgeS003G028082P01U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = q11EdgeS003G028082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G028082P01AtanArgument_exact : q11EdgeS003G028082P01U / q11EdgeS003G028082Y = q11EdgeS003G028082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G028082P01U = N3.frac (201500573123509262783) (103121528706189522500) := rfl
  have hBridge2 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
  have hInt3 : (103121528706189522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40459373065000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16183749226000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (201500573123509262783 : Int) * 41248611482475809 * (40459373065000000000 : Int) = (201500573123509262783 : Int) * 103121528706189522500 * (16183749226000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G028082P01U / q11EdgeS003G028082Y) = N3.frac (201500573123509262783) (40459373065000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G028082P01AtanArgument = N3.frac (201500573123509262783) (40459373065000000000) := rfl
  have hInt10 : (40459373065000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40459373065000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201500573123509262783 : Int) * 40459373065000000000 = (201500573123509262783 : Int) * 40459373065000000000 := rfl
  have hBridge13 : (q11EdgeS003G028082P01U / q11EdgeS003G028082Y) = q11EdgeS003G028082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G028082P01LogK : Int := 2
def q11EdgeS003G028082P01LogDown : Rat := ((545920402355 : Rat) / 549755813888)
def q11EdgeS003G028082P01LogUp : Rat := ((1091840804711 : Rat) / 1099511627776)
def q11EdgeS003G028082P01LogY : Rat := ((-3835411533 : Rat) / 1095676216243)
theorem q11EdgeS003G028082P01LogK_exact : logRed q11EdgeS003G028082P01LogArgument = q11EdgeS003G028082P01LogK := by
  have hBridge1 : q11EdgeS003G028082P01LogArgument = N3.frac (42239441837915550952643687311200148905089) (10634049682701469734284401688778006250000) := rfl
  have hInt2 : (10634049682701469734284401688778006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3153590769562748322969616400976805697809 : Int) * 42239441837915550952643687311200148905089 + (-12526358054187073684902127275235562959033 : Int) * 10634049682701469734284401688778006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G028082P01LogArgument.num = (42239441837915550952643687311200148905089 : Int) ∧ q11EdgeS003G028082P01LogArgument.den = (10634049682701469734284401688778006250000 : Nat) := N3.canonical hInt2 (3153590769562748322969616400976805697809) (-12526358054187073684902127275235562959033) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 42239441837915550952643687311200148905089 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (42239441837915550952643687311200148905089 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 42239441837915550952643687311200148905089 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 10634049682701469734284401688778006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10634049682701469734284401688778006250000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10634049682701469734284401688778006250000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (10634049682701469734284401688778006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42239441837915550952643687311200148905089 : Int) * 1 * (42536198730805878937137606755112025000000 : Int) = (42239441837915550952643687311200148905089 : Int) * 10634049682701469734284401688778006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G028082P01LogArgument / pow2z (2 : Int)) = N3.frac (42239441837915550952643687311200148905089) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (42536198730805878937137606755112025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42536198730805878937137606755112024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (42239441837915550952643687311200148905089 : Int) * 3 ≤ (4 : Int) * 42536198730805878937137606755112025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43426469409476862890619365086847653284733 rfl
  have hBridge42 : (q11EdgeS003G028082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (42536198730805878937137606755112025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42536198730805878937137606755112024999999 rfl
  have hInt45 : (2 : Int) * 42536198730805878937137606755112025000000 ≤ (42239441837915550952643687311200148905089 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41645928052134894983655848423376396715267 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G028082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G028082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G028082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 42239441837915550952643687311200148905089 : Int) - (Nat.log2 10634049682701469734284401688778006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G028082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G028082P01LogDown_exact : rdn (q11EdgeS003G028082P01LogArgument / pow2z q11EdgeS003G028082P01LogK) = q11EdgeS003G028082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G028082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G028082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P01LogArgument = N3.frac (42239441837915550952643687311200148905089) (10634049682701469734284401688778006250000) := rfl
  have hInt10 : (10634049682701469734284401688778006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42239441837915550952643687311200148905089 : Int) * 1 * (42536198730805878937137606755112025000000 : Int) = (42239441837915550952643687311200148905089 : Int) * 10634049682701469734284401688778006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P01LogArgument / pow2z q11EdgeS003G028082P01LogK) = N3.frac (42239441837915550952643687311200148905089) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (42536198730805878937137606755112025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1091840804710 : Int) * 42536198730805878937137606755112025000000 ≤ (42239441837915550952643687311200148905089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8633057241964062563387116570352770152064 rfl
  have hInt18 : (42239441837915550952643687311200148905089 : Int) * 1099511627776 < ((1091840804710 : Int)+1) * 42536198730805878937137606755112025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33903141488841816373750490184759254847935 rfl
  have hBridge19 : (rdn (q11EdgeS003G028082P01LogArgument / pow2z q11EdgeS003G028082P01LogK)) = N3.frac (1091840804710) 1099511627776 := root129_rdn_cert (1091840804710 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082P01LogDown = N3.frac (545920402355) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1091840804710 : Int) * 549755813888 = (545920402355 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G028082P01LogArgument / pow2z q11EdgeS003G028082P01LogK)) = q11EdgeS003G028082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082P01LogUp_exact : rup (q11EdgeS003G028082P01LogArgument / pow2z q11EdgeS003G028082P01LogK) = q11EdgeS003G028082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G028082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G028082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P01LogArgument = N3.frac (42239441837915550952643687311200148905089) (10634049682701469734284401688778006250000) := rfl
  have hInt10 : (10634049682701469734284401688778006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42239441837915550952643687311200148905089 : Int) * 1 * (42536198730805878937137606755112025000000 : Int) = (42239441837915550952643687311200148905089 : Int) * 10634049682701469734284401688778006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P01LogArgument / pow2z q11EdgeS003G028082P01LogK) = N3.frac (42239441837915550952643687311200148905089) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (42536198730805878937137606755112025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1091840804711 : Int)-1) * 42536198730805878937137606755112025000000 < (42239441837915550952643687311200148905089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8633057241964062563387116570352770152063 rfl
  have hInt18 : (42239441837915550952643687311200148905089 : Int) * 1099511627776 ≤ (1091840804711 : Int) * 42536198730805878937137606755112025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33903141488841816373750490184759254847936 rfl
  have hBridge19 : (rup (q11EdgeS003G028082P01LogArgument / pow2z q11EdgeS003G028082P01LogK)) = N3.frac (1091840804711) 1099511627776 := root129_rup_cert (1091840804711 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082P01LogUp = N3.frac (1091840804711) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1091840804711 : Int) * 1099511627776 = (1091840804711 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G028082P01LogArgument / pow2z q11EdgeS003G028082P01LogK)) = q11EdgeS003G028082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082P01LogY_exact : logCoordinate q11EdgeS003G028082P01LogDown = q11EdgeS003G028082P01LogY := by
  have hBridge1 : q11EdgeS003G028082P01LogDown = N3.frac (545920402355) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((545920402355 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-3835411533 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G028082P01LogDown - (1 : Rat)) = N3.frac (-3835411533) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((545920402355 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1095676216243 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G028082P01LogDown + (1 : Rat)) = N3.frac (1095676216243) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-3835411533 : Int) * 549755813888 * (1095676216243 : Int) = (-3835411533 : Int) * 549755813888 * (1095676216243 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G028082P01LogDown - (1 : Rat)) / (q11EdgeS003G028082P01LogDown + (1 : Rat))) = N3.frac (-3835411533) (1095676216243) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G028082P01LogDown = ((q11EdgeS003G028082P01LogDown - (1 : Rat)) / (q11EdgeS003G028082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G028082P01LogDown = N3.frac (-3835411533) (1095676216243) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G028082P01LogY = N3.frac (-3835411533) (1095676216243) := rfl
  have hInt23 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-3835411533 : Int) * 1095676216243 = (-3835411533 : Int) * 1095676216243 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G028082P01LogDown = q11EdgeS003G028082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G028082P01LogH0 : Rat := ((137147156882916284445707934439772988471113566537208978890835640130293254420109112379794544996733167981161244692606862714164 : Rat) / 137146596704406547204669327313249771746535609197405753399154636795811672359186251289198400501916451701865958207062170763695)
def q11EdgeS003G028082P01LogH1 : Rat := ((114241463734263528509503341818575495263945164581242951652541960465641993765309695775302742303382263 : Rat) / 342721871459237169452094533648332009770918497459168510522333799467977180882204881400502868373092165)
def q11EdgeS003G028082P01LogH2 : Rat := ((19032239477208069885136663773872986180890536438317718920748890852994155424 : Rat) / 95160364488325106666640840938431998308274664489613365001811800059002245695)
def q11EdgeS003G028082P01LogH3 : Rat := ((2264788871792282221614930271186122571854729970913 : Rat) / 15853371010716950698267357745965098960029678756411)
def q11EdgeS003G028082P01LogH4 : Rat := ((13205702472680997492076340 : Rat) / 118850130713217152406469851)
def q11EdgeS003G028082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082P01LogP1 : Rat := ((14710381627469410089 : Rat) / 1200506370840577297035049)
def q11EdgeS003G028082P01LogP2 : Rat := ((216395327625789570226728415437654987921 : Rat) / 1441215546428813699842487067815008996366334432401)
def q11EdgeS003G028082P01LogP3 : Rat := ((3183257851776638575231497947628303433947403929298290534969 : Rat) / 1730188445242274666666197107971490878332266627083879363669305455618222649)
def q11EdgeS003G028082P01LogP4 : Rat := ((46826937818272806756417305402199853707120418099745436587886838882130655902241 : Rat) / 2077102251268104057285421416050497028914657560358597033468689693745316247770938675154562838624801)
def q11EdgeS003G028082P01LogP5 : Rat := ((688842125752572798432195497779178222005298851615499899153462841712867836559374726222806323109449 : Rat) / 2493574485534664494630351405695450395391556530861922789075538850832939497439750023439970918216662758215744694673857650249)
def q11EdgeS003G028082P01LogP6 : Rat := ((10133130550897619885593407445093978569223198674987218077335882241601298249588895070840698787869262229654092211830961 : Rat) / 2993552056049879682622858830717598734318513544488875584976041604721420780386965636852621591438475876144489322623802212900901782142699833736577201)
theorem q11EdgeS003G028082P01LogH6_exact : hsum (q11EdgeS003G028082P01LogY ^ 2) 6 0 = q11EdgeS003G028082P01LogH6 := by
  have hBridge1 : q11EdgeS003G028082P01LogY = N3.frac (-3835411533) (1095676216243) := rfl
  have hInt2 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3835411533 : Int) * (-3835411533 : Int) * (1200506370840577297035049 : Int) = (14710381627469410089 : Int) * 1095676216243 * 1095676216243 := rfl
  have hBridge6 : (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) = N3.frac (14710381627469410089) (1200506370840577297035049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P01LogY ^ 2) = (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) := pow_two q11EdgeS003G028082P01LogY
  have hBridge8 : (q11EdgeS003G028082P01LogY ^ 2) = N3.frac (14710381627469410089) (1200506370840577297035049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G028082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G028082P01LogH5_exact : hsum (q11EdgeS003G028082P01LogY ^ 2) 5 1 = q11EdgeS003G028082P01LogH5 := by
  have hBridge1 : q11EdgeS003G028082P01LogY = N3.frac (-3835411533) (1095676216243) := rfl
  have hInt2 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3835411533 : Int) * (-3835411533 : Int) * (1200506370840577297035049 : Int) = (14710381627469410089 : Int) * 1095676216243 * 1095676216243 := rfl
  have hBridge6 : (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) = N3.frac (14710381627469410089) (1200506370840577297035049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P01LogY ^ 2) = (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) := pow_two q11EdgeS003G028082P01LogY
  have hBridge8 : (q11EdgeS003G028082P01LogY ^ 2) = N3.frac (14710381627469410089) (1200506370840577297035049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14710381627469410089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1200506370840577297035049 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G028082P01LogY ^ 2) * q11EdgeS003G028082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082P01LogY ^ 2) * q11EdgeS003G028082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082P01LogY ^ 2) * q11EdgeS003G028082P01LogH6)) = q11EdgeS003G028082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P01LogY ^ 2) 5 0 q11EdgeS003G028082P01LogH6 q11EdgeS003G028082P01LogH5 q11EdgeS003G028082P01LogH6_exact hBridge32
theorem q11EdgeS003G028082P01LogH4_exact : hsum (q11EdgeS003G028082P01LogY ^ 2) 4 2 = q11EdgeS003G028082P01LogH4 := by
  have hBridge1 : q11EdgeS003G028082P01LogY = N3.frac (-3835411533) (1095676216243) := rfl
  have hInt2 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3835411533 : Int) * (-3835411533 : Int) * (1200506370840577297035049 : Int) = (14710381627469410089 : Int) * 1095676216243 * 1095676216243 := rfl
  have hBridge6 : (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) = N3.frac (14710381627469410089) (1200506370840577297035049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P01LogY ^ 2) = (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) := pow_two q11EdgeS003G028082P01LogY
  have hBridge8 : (q11EdgeS003G028082P01LogY ^ 2) = N3.frac (14710381627469410089) (1200506370840577297035049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P01LogH4 = N3.frac (13205702472680997492076340) (118850130713217152406469851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13205570079246350267385539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14710381627469410089 : Int) * (1 : Int) * (13205570079246350267385539 : Int) = (14710381627469410089 : Int) * 1200506370840577297035049 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G028082P01LogY ^ 2) * q11EdgeS003G028082P01LogH5) = N3.frac (14710381627469410089) (13205570079246350267385539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13205570079246350267385539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118850130713217152406469851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13205570079246350267385539 + (14710381627469410089 : Int) * 9) * (118850130713217152406469851 : Int) = (13205702472680997492076340 : Int) * 9 * 13205570079246350267385539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082P01LogY ^ 2) * q11EdgeS003G028082P01LogH5)) = N3.frac (13205702472680997492076340) (118850130713217152406469851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118850130713217152406469851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118850130713217152406469851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13205702472680997492076340 : Int) * 118850130713217152406469851 = (13205702472680997492076340 : Int) * 118850130713217152406469851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082P01LogY ^ 2) * q11EdgeS003G028082P01LogH5)) = q11EdgeS003G028082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P01LogY ^ 2) 4 1 q11EdgeS003G028082P01LogH5 q11EdgeS003G028082P01LogH4 q11EdgeS003G028082P01LogH5_exact hBridge32
theorem q11EdgeS003G028082P01LogH3_exact : hsum (q11EdgeS003G028082P01LogY ^ 2) 3 3 = q11EdgeS003G028082P01LogH3 := by
  have hBridge1 : q11EdgeS003G028082P01LogY = N3.frac (-3835411533) (1095676216243) := rfl
  have hInt2 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3835411533 : Int) * (-3835411533 : Int) * (1200506370840577297035049 : Int) = (14710381627469410089 : Int) * 1095676216243 * 1095676216243 := rfl
  have hBridge6 : (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) = N3.frac (14710381627469410089) (1200506370840577297035049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P01LogY ^ 2) = (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) := pow_two q11EdgeS003G028082P01LogY
  have hBridge8 : (q11EdgeS003G028082P01LogY ^ 2) = N3.frac (14710381627469410089) (1200506370840577297035049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P01LogH3 = N3.frac (2264788871792282221614930271186122571854729970913) (15853371010716950698267357745965098960029678756411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P01LogH4 = N3.frac (13205702472680997492076340) (118850130713217152406469851) := rfl
  have hInt19 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118850130713217152406469851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15853371010716950698267357745965098960029678756411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14710381627469410089 : Int) * (13205702472680997492076340 : Int) * (15853371010716950698267357745965098960029678756411 : Int) = (21584547003550433879164619679863279061577140 : Int) * 1200506370840577297035049 * 118850130713217152406469851 := rfl
  have hBridge23 : ((q11EdgeS003G028082P01LogY ^ 2) * q11EdgeS003G028082P01LogH4) = N3.frac (21584547003550433879164619679863279061577140) (15853371010716950698267357745965098960029678756411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15853371010716950698267357745965098960029678756411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15853371010716950698267357745965098960029678756411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15853371010716950698267357745965098960029678756411 + (21584547003550433879164619679863279061577140 : Int) * 7) * (15853371010716950698267357745965098960029678756411 : Int) = (2264788871792282221614930271186122571854729970913 : Int) * 7 * 15853371010716950698267357745965098960029678756411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082P01LogY ^ 2) * q11EdgeS003G028082P01LogH4)) = N3.frac (2264788871792282221614930271186122571854729970913) (15853371010716950698267357745965098960029678756411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15853371010716950698267357745965098960029678756411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15853371010716950698267357745965098960029678756411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2264788871792282221614930271186122571854729970913 : Int) * 15853371010716950698267357745965098960029678756411 = (2264788871792282221614930271186122571854729970913 : Int) * 15853371010716950698267357745965098960029678756411 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082P01LogY ^ 2) * q11EdgeS003G028082P01LogH4)) = q11EdgeS003G028082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P01LogY ^ 2) 3 2 q11EdgeS003G028082P01LogH4 q11EdgeS003G028082P01LogH3 q11EdgeS003G028082P01LogH4_exact hBridge32
theorem q11EdgeS003G028082P01LogH2_exact : hsum (q11EdgeS003G028082P01LogY ^ 2) 2 4 = q11EdgeS003G028082P01LogH2 := by
  have hBridge1 : q11EdgeS003G028082P01LogY = N3.frac (-3835411533) (1095676216243) := rfl
  have hInt2 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3835411533 : Int) * (-3835411533 : Int) * (1200506370840577297035049 : Int) = (14710381627469410089 : Int) * 1095676216243 * 1095676216243 := rfl
  have hBridge6 : (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) = N3.frac (14710381627469410089) (1200506370840577297035049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P01LogY ^ 2) = (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) := pow_two q11EdgeS003G028082P01LogY
  have hBridge8 : (q11EdgeS003G028082P01LogY ^ 2) = N3.frac (14710381627469410089) (1200506370840577297035049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P01LogH2 = N3.frac (19032239477208069885136663773872986180890536438317718920748890852994155424) (95160364488325106666640840938431998308274664489613365001811800059002245695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P01LogH3 = N3.frac (2264788871792282221614930271186122571854729970913) (15853371010716950698267357745965098960029678756411) := rfl
  have hInt19 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15853371010716950698267357745965098960029678756411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19032072897665021333328168187686399661654932897922673000362360011800449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14710381627469410089 : Int) * (2264788871792282221614930271186122571854729970913 : Int) * (19032072897665021333328168187686399661654932897922673000362360011800449139 : Int) = (33315908609710361699117237317303847120708079009184077306168238741257 : Int) * 1200506370840577297035049 * 15853371010716950698267357745965098960029678756411 := rfl
  have hBridge23 : ((q11EdgeS003G028082P01LogY ^ 2) * q11EdgeS003G028082P01LogH3) = N3.frac (33315908609710361699117237317303847120708079009184077306168238741257) (19032072897665021333328168187686399661654932897922673000362360011800449139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19032072897665021333328168187686399661654932897922673000362360011800449139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95160364488325106666640840938431998308274664489613365001811800059002245695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19032072897665021333328168187686399661654932897922673000362360011800449139 + (33315908609710361699117237317303847120708079009184077306168238741257 : Int) * 5) * (95160364488325106666640840938431998308274664489613365001811800059002245695 : Int) = (19032239477208069885136663773872986180890536438317718920748890852994155424 : Int) * 5 * 19032072897665021333328168187686399661654932897922673000362360011800449139 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082P01LogY ^ 2) * q11EdgeS003G028082P01LogH3)) = N3.frac (19032239477208069885136663773872986180890536438317718920748890852994155424) (95160364488325106666640840938431998308274664489613365001811800059002245695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95160364488325106666640840938431998308274664489613365001811800059002245695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95160364488325106666640840938431998308274664489613365001811800059002245695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19032239477208069885136663773872986180890536438317718920748890852994155424 : Int) * 95160364488325106666640840938431998308274664489613365001811800059002245695 = (19032239477208069885136663773872986180890536438317718920748890852994155424 : Int) * 95160364488325106666640840938431998308274664489613365001811800059002245695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082P01LogY ^ 2) * q11EdgeS003G028082P01LogH3)) = q11EdgeS003G028082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P01LogY ^ 2) 2 3 q11EdgeS003G028082P01LogH3 q11EdgeS003G028082P01LogH2 q11EdgeS003G028082P01LogH3_exact hBridge32
theorem q11EdgeS003G028082P01LogH1_exact : hsum (q11EdgeS003G028082P01LogY ^ 2) 1 5 = q11EdgeS003G028082P01LogH1 := by
  have hBridge1 : q11EdgeS003G028082P01LogY = N3.frac (-3835411533) (1095676216243) := rfl
  have hInt2 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3835411533 : Int) * (-3835411533 : Int) * (1200506370840577297035049 : Int) = (14710381627469410089 : Int) * 1095676216243 * 1095676216243 := rfl
  have hBridge6 : (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) = N3.frac (14710381627469410089) (1200506370840577297035049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P01LogY ^ 2) = (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) := pow_two q11EdgeS003G028082P01LogY
  have hBridge8 : (q11EdgeS003G028082P01LogY ^ 2) = N3.frac (14710381627469410089) (1200506370840577297035049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P01LogH1 = N3.frac (114241463734263528509503341818575495263945164581242951652541960465641993765309695775302742303382263) (342721871459237169452094533648332009770918497459168510522333799467977180882204881400502868373092165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P01LogH2 = N3.frac (19032239477208069885136663773872986180890536438317718920748890852994155424) (95160364488325106666640840938431998308274664489613365001811800059002245695) := rfl
  have hInt19 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95160364488325106666640840938431998308274664489613365001811800059002245695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (114240623819745723150698177882777336590306165819722836840777933155992393627401627133500956124364055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14710381627469410089 : Int) * (19032239477208069885136663773872986180890536438317718920748890852994155424 : Int) * (114240623819745723150698177882777336590306165819722836840777933155992393627401627133500956124364055 : Int) = (279971505935119601721311932719557879666253840038270588009103216533379302689547267262059672736 : Int) * 1200506370840577297035049 * 95160364488325106666640840938431998308274664489613365001811800059002245695 := rfl
  have hBridge23 : ((q11EdgeS003G028082P01LogY ^ 2) * q11EdgeS003G028082P01LogH2) = N3.frac (279971505935119601721311932719557879666253840038270588009103216533379302689547267262059672736) (114240623819745723150698177882777336590306165819722836840777933155992393627401627133500956124364055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (114240623819745723150698177882777336590306165819722836840777933155992393627401627133500956124364055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (342721871459237169452094533648332009770918497459168510522333799467977180882204881400502868373092165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 114240623819745723150698177882777336590306165819722836840777933155992393627401627133500956124364055 + (279971505935119601721311932719557879666253840038270588009103216533379302689547267262059672736 : Int) * 3) * (342721871459237169452094533648332009770918497459168510522333799467977180882204881400502868373092165 : Int) = (114241463734263528509503341818575495263945164581242951652541960465641993765309695775302742303382263 : Int) * 3 * 114240623819745723150698177882777336590306165819722836840777933155992393627401627133500956124364055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082P01LogY ^ 2) * q11EdgeS003G028082P01LogH2)) = N3.frac (114241463734263528509503341818575495263945164581242951652541960465641993765309695775302742303382263) (342721871459237169452094533648332009770918497459168510522333799467977180882204881400502868373092165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (342721871459237169452094533648332009770918497459168510522333799467977180882204881400502868373092165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (342721871459237169452094533648332009770918497459168510522333799467977180882204881400502868373092165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114241463734263528509503341818575495263945164581242951652541960465641993765309695775302742303382263 : Int) * 342721871459237169452094533648332009770918497459168510522333799467977180882204881400502868373092165 = (114241463734263528509503341818575495263945164581242951652541960465641993765309695775302742303382263 : Int) * 342721871459237169452094533648332009770918497459168510522333799467977180882204881400502868373092165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082P01LogY ^ 2) * q11EdgeS003G028082P01LogH2)) = q11EdgeS003G028082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P01LogY ^ 2) 1 4 q11EdgeS003G028082P01LogH2 q11EdgeS003G028082P01LogH1 q11EdgeS003G028082P01LogH2_exact hBridge32
theorem q11EdgeS003G028082P01LogH0_exact : hsum (q11EdgeS003G028082P01LogY ^ 2) 0 6 = q11EdgeS003G028082P01LogH0 := by
  have hBridge1 : q11EdgeS003G028082P01LogY = N3.frac (-3835411533) (1095676216243) := rfl
  have hInt2 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3835411533 : Int) * (-3835411533 : Int) * (1200506370840577297035049 : Int) = (14710381627469410089 : Int) * 1095676216243 * 1095676216243 := rfl
  have hBridge6 : (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) = N3.frac (14710381627469410089) (1200506370840577297035049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P01LogY ^ 2) = (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) := pow_two q11EdgeS003G028082P01LogY
  have hBridge8 : (q11EdgeS003G028082P01LogY ^ 2) = N3.frac (14710381627469410089) (1200506370840577297035049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P01LogH0 = N3.frac (137147156882916284445707934439772988471113566537208978890835640130293254420109112379794544996733167981161244692606862714164) (137146596704406547204669327313249771746535609197405753399154636795811672359186251289198400501916451701865958207062170763695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P01LogH1 = N3.frac (114241463734263528509503341818575495263945164581242951652541960465641993765309695775302742303382263) (342721871459237169452094533648332009770918497459168510522333799467977180882204881400502868373092165) := rfl
  have hInt19 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (342721871459237169452094533648332009770918497459168510522333799467977180882204881400502868373092165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137146596704406547204669327313249771746535609197405753399154636795811672359186251289198400501916451701865958207062170763695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14710381627469410089 : Int) * (114241463734263528509503341818575495263945164581242951652541960465641993765309695775302742303382263 : Int) * (137146596704406547204669327313249771746535609197405753399154636795811672359186251289198400501916451701865958207062170763695 : Int) = (560178509737241038607126523216724577957339803225491681003334481582060922861090596144494816716279295286485544691950469 : Int) * 1200506370840577297035049 * 342721871459237169452094533648332009770918497459168510522333799467977180882204881400502868373092165 := rfl
  have hBridge23 : ((q11EdgeS003G028082P01LogY ^ 2) * q11EdgeS003G028082P01LogH1) = N3.frac (560178509737241038607126523216724577957339803225491681003334481582060922861090596144494816716279295286485544691950469) (137146596704406547204669327313249771746535609197405753399154636795811672359186251289198400501916451701865958207062170763695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (137146596704406547204669327313249771746535609197405753399154636795811672359186251289198400501916451701865958207062170763695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137146596704406547204669327313249771746535609197405753399154636795811672359186251289198400501916451701865958207062170763695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 137146596704406547204669327313249771746535609197405753399154636795811672359186251289198400501916451701865958207062170763695 + (560178509737241038607126523216724577957339803225491681003334481582060922861090596144494816716279295286485544691950469 : Int) * 1) * (137146596704406547204669327313249771746535609197405753399154636795811672359186251289198400501916451701865958207062170763695 : Int) = (137147156882916284445707934439772988471113566537208978890835640130293254420109112379794544996733167981161244692606862714164 : Int) * 1 * 137146596704406547204669327313249771746535609197405753399154636795811672359186251289198400501916451701865958207062170763695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082P01LogY ^ 2) * q11EdgeS003G028082P01LogH1)) = N3.frac (137147156882916284445707934439772988471113566537208978890835640130293254420109112379794544996733167981161244692606862714164) (137146596704406547204669327313249771746535609197405753399154636795811672359186251289198400501916451701865958207062170763695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (137146596704406547204669327313249771746535609197405753399154636795811672359186251289198400501916451701865958207062170763695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (137146596704406547204669327313249771746535609197405753399154636795811672359186251289198400501916451701865958207062170763695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (137147156882916284445707934439772988471113566537208978890835640130293254420109112379794544996733167981161244692606862714164 : Int) * 137146596704406547204669327313249771746535609197405753399154636795811672359186251289198400501916451701865958207062170763695 = (137147156882916284445707934439772988471113566537208978890835640130293254420109112379794544996733167981161244692606862714164 : Int) * 137146596704406547204669327313249771746535609197405753399154636795811672359186251289198400501916451701865958207062170763695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082P01LogY ^ 2) * q11EdgeS003G028082P01LogH1)) = q11EdgeS003G028082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P01LogY ^ 2) 0 5 q11EdgeS003G028082P01LogH1 q11EdgeS003G028082P01LogH0 q11EdgeS003G028082P01LogH1_exact hBridge32
theorem q11EdgeS003G028082P01LogP0_exact : (q11EdgeS003G028082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G028082P01LogP0 := by
  have hBridge1 : q11EdgeS003G028082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G028082P01LogP1_exact : (q11EdgeS003G028082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G028082P01LogP1 := by
  have hBridge1 : q11EdgeS003G028082P01LogP1 = N3.frac (14710381627469410089) (1200506370840577297035049) := rfl
  have hBridge2 : q11EdgeS003G028082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082P01LogY = N3.frac (-3835411533) (1095676216243) := rfl
  have hInt4 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3835411533 : Int) * (-3835411533 : Int) * (1200506370840577297035049 : Int) = (14710381627469410089 : Int) * 1095676216243 * 1095676216243 := rfl
  have hBridge8 : (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) = N3.frac (14710381627469410089) (1200506370840577297035049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P01LogY ^ 2) = (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) := pow_two q11EdgeS003G028082P01LogY
  have hBridge10 : (q11EdgeS003G028082P01LogY ^ 2) = N3.frac (14710381627469410089) (1200506370840577297035049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (14710381627469410089 : Int) * (1200506370840577297035049 : Int) = (14710381627469410089 : Int) * 1 * 1200506370840577297035049 := rfl
  have hBridge15 : (q11EdgeS003G028082P01LogP0 * (q11EdgeS003G028082P01LogY ^ 2)) = N3.frac (14710381627469410089) (1200506370840577297035049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14710381627469410089 : Int) * 1200506370840577297035049 = (14710381627469410089 : Int) * 1200506370840577297035049 := rfl
  have hBridge19 : (q11EdgeS003G028082P01LogP0 * (q11EdgeS003G028082P01LogY ^ 2)) = q11EdgeS003G028082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P01LogY ^ 2) 0 q11EdgeS003G028082P01LogP0 q11EdgeS003G028082P01LogP1 q11EdgeS003G028082P01LogP0_exact hBridge19
theorem q11EdgeS003G028082P01LogP2_exact : (q11EdgeS003G028082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G028082P01LogP2 := by
  have hBridge1 : q11EdgeS003G028082P01LogP2 = N3.frac (216395327625789570226728415437654987921) (1441215546428813699842487067815008996366334432401) := rfl
  have hBridge2 : q11EdgeS003G028082P01LogP1 = N3.frac (14710381627469410089) (1200506370840577297035049) := rfl
  have hBridge3 : q11EdgeS003G028082P01LogY = N3.frac (-3835411533) (1095676216243) := rfl
  have hInt4 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3835411533 : Int) * (-3835411533 : Int) * (1200506370840577297035049 : Int) = (14710381627469410089 : Int) * 1095676216243 * 1095676216243 := rfl
  have hBridge8 : (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) = N3.frac (14710381627469410089) (1200506370840577297035049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P01LogY ^ 2) = (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) := pow_two q11EdgeS003G028082P01LogY
  have hBridge10 : (q11EdgeS003G028082P01LogY ^ 2) = N3.frac (14710381627469410089) (1200506370840577297035049) := hBridge9.trans hBridge8
  have hInt11 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1441215546428813699842487067815008996366334432401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14710381627469410089 : Int) * (14710381627469410089 : Int) * (1441215546428813699842487067815008996366334432401 : Int) = (216395327625789570226728415437654987921 : Int) * 1200506370840577297035049 * 1200506370840577297035049 := rfl
  have hBridge15 : (q11EdgeS003G028082P01LogP1 * (q11EdgeS003G028082P01LogY ^ 2)) = N3.frac (216395327625789570226728415437654987921) (1441215546428813699842487067815008996366334432401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1441215546428813699842487067815008996366334432401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1441215546428813699842487067815008996366334432401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (216395327625789570226728415437654987921 : Int) * 1441215546428813699842487067815008996366334432401 = (216395327625789570226728415437654987921 : Int) * 1441215546428813699842487067815008996366334432401 := rfl
  have hBridge19 : (q11EdgeS003G028082P01LogP1 * (q11EdgeS003G028082P01LogY ^ 2)) = q11EdgeS003G028082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P01LogY ^ 2) 1 q11EdgeS003G028082P01LogP1 q11EdgeS003G028082P01LogP2 q11EdgeS003G028082P01LogP1_exact hBridge19
theorem q11EdgeS003G028082P01LogP3_exact : (q11EdgeS003G028082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G028082P01LogP3 := by
  have hBridge1 : q11EdgeS003G028082P01LogP3 = N3.frac (3183257851776638575231497947628303433947403929298290534969) (1730188445242274666666197107971490878332266627083879363669305455618222649) := rfl
  have hBridge2 : q11EdgeS003G028082P01LogP2 = N3.frac (216395327625789570226728415437654987921) (1441215546428813699842487067815008996366334432401) := rfl
  have hBridge3 : q11EdgeS003G028082P01LogY = N3.frac (-3835411533) (1095676216243) := rfl
  have hInt4 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3835411533 : Int) * (-3835411533 : Int) * (1200506370840577297035049 : Int) = (14710381627469410089 : Int) * 1095676216243 * 1095676216243 := rfl
  have hBridge8 : (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) = N3.frac (14710381627469410089) (1200506370840577297035049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P01LogY ^ 2) = (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) := pow_two q11EdgeS003G028082P01LogY
  have hBridge10 : (q11EdgeS003G028082P01LogY ^ 2) = N3.frac (14710381627469410089) (1200506370840577297035049) := hBridge9.trans hBridge8
  have hInt11 : (1441215546428813699842487067815008996366334432401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1730188445242274666666197107971490878332266627083879363669305455618222649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (216395327625789570226728415437654987921 : Int) * (14710381627469410089 : Int) * (1730188445242274666666197107971490878332266627083879363669305455618222649 : Int) = (3183257851776638575231497947628303433947403929298290534969 : Int) * 1441215546428813699842487067815008996366334432401 * 1200506370840577297035049 := rfl
  have hBridge15 : (q11EdgeS003G028082P01LogP2 * (q11EdgeS003G028082P01LogY ^ 2)) = N3.frac (3183257851776638575231497947628303433947403929298290534969) (1730188445242274666666197107971490878332266627083879363669305455618222649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1730188445242274666666197107971490878332266627083879363669305455618222649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1730188445242274666666197107971490878332266627083879363669305455618222649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3183257851776638575231497947628303433947403929298290534969 : Int) * 1730188445242274666666197107971490878332266627083879363669305455618222649 = (3183257851776638575231497947628303433947403929298290534969 : Int) * 1730188445242274666666197107971490878332266627083879363669305455618222649 := rfl
  have hBridge19 : (q11EdgeS003G028082P01LogP2 * (q11EdgeS003G028082P01LogY ^ 2)) = q11EdgeS003G028082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P01LogY ^ 2) 2 q11EdgeS003G028082P01LogP2 q11EdgeS003G028082P01LogP3 q11EdgeS003G028082P01LogP2_exact hBridge19
theorem q11EdgeS003G028082P01LogP4_exact : (q11EdgeS003G028082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G028082P01LogP4 := by
  have hBridge1 : q11EdgeS003G028082P01LogP4 = N3.frac (46826937818272806756417305402199853707120418099745436587886838882130655902241) (2077102251268104057285421416050497028914657560358597033468689693745316247770938675154562838624801) := rfl
  have hBridge2 : q11EdgeS003G028082P01LogP3 = N3.frac (3183257851776638575231497947628303433947403929298290534969) (1730188445242274666666197107971490878332266627083879363669305455618222649) := rfl
  have hBridge3 : q11EdgeS003G028082P01LogY = N3.frac (-3835411533) (1095676216243) := rfl
  have hInt4 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3835411533 : Int) * (-3835411533 : Int) * (1200506370840577297035049 : Int) = (14710381627469410089 : Int) * 1095676216243 * 1095676216243 := rfl
  have hBridge8 : (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) = N3.frac (14710381627469410089) (1200506370840577297035049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P01LogY ^ 2) = (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) := pow_two q11EdgeS003G028082P01LogY
  have hBridge10 : (q11EdgeS003G028082P01LogY ^ 2) = N3.frac (14710381627469410089) (1200506370840577297035049) := hBridge9.trans hBridge8
  have hInt11 : (1730188445242274666666197107971490878332266627083879363669305455618222649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2077102251268104057285421416050497028914657560358597033468689693745316247770938675154562838624801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3183257851776638575231497947628303433947403929298290534969 : Int) * (14710381627469410089 : Int) * (2077102251268104057285421416050497028914657560358597033468689693745316247770938675154562838624801 : Int) = (46826937818272806756417305402199853707120418099745436587886838882130655902241 : Int) * 1730188445242274666666197107971490878332266627083879363669305455618222649 * 1200506370840577297035049 := rfl
  have hBridge15 : (q11EdgeS003G028082P01LogP3 * (q11EdgeS003G028082P01LogY ^ 2)) = N3.frac (46826937818272806756417305402199853707120418099745436587886838882130655902241) (2077102251268104057285421416050497028914657560358597033468689693745316247770938675154562838624801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2077102251268104057285421416050497028914657560358597033468689693745316247770938675154562838624801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2077102251268104057285421416050497028914657560358597033468689693745316247770938675154562838624801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46826937818272806756417305402199853707120418099745436587886838882130655902241 : Int) * 2077102251268104057285421416050497028914657560358597033468689693745316247770938675154562838624801 = (46826937818272806756417305402199853707120418099745436587886838882130655902241 : Int) * 2077102251268104057285421416050497028914657560358597033468689693745316247770938675154562838624801 := rfl
  have hBridge19 : (q11EdgeS003G028082P01LogP3 * (q11EdgeS003G028082P01LogY ^ 2)) = q11EdgeS003G028082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P01LogY ^ 2) 3 q11EdgeS003G028082P01LogP3 q11EdgeS003G028082P01LogP4 q11EdgeS003G028082P01LogP3_exact hBridge19
theorem q11EdgeS003G028082P01LogP5_exact : (q11EdgeS003G028082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G028082P01LogP5 := by
  have hBridge1 : q11EdgeS003G028082P01LogP5 = N3.frac (688842125752572798432195497779178222005298851615499899153462841712867836559374726222806323109449) (2493574485534664494630351405695450395391556530861922789075538850832939497439750023439970918216662758215744694673857650249) := rfl
  have hBridge2 : q11EdgeS003G028082P01LogP4 = N3.frac (46826937818272806756417305402199853707120418099745436587886838882130655902241) (2077102251268104057285421416050497028914657560358597033468689693745316247770938675154562838624801) := rfl
  have hBridge3 : q11EdgeS003G028082P01LogY = N3.frac (-3835411533) (1095676216243) := rfl
  have hInt4 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3835411533 : Int) * (-3835411533 : Int) * (1200506370840577297035049 : Int) = (14710381627469410089 : Int) * 1095676216243 * 1095676216243 := rfl
  have hBridge8 : (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) = N3.frac (14710381627469410089) (1200506370840577297035049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P01LogY ^ 2) = (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) := pow_two q11EdgeS003G028082P01LogY
  have hBridge10 : (q11EdgeS003G028082P01LogY ^ 2) = N3.frac (14710381627469410089) (1200506370840577297035049) := hBridge9.trans hBridge8
  have hInt11 : (2077102251268104057285421416050497028914657560358597033468689693745316247770938675154562838624801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2493574485534664494630351405695450395391556530861922789075538850832939497439750023439970918216662758215744694673857650249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46826937818272806756417305402199853707120418099745436587886838882130655902241 : Int) * (14710381627469410089 : Int) * (2493574485534664494630351405695450395391556530861922789075538850832939497439750023439970918216662758215744694673857650249 : Int) = (688842125752572798432195497779178222005298851615499899153462841712867836559374726222806323109449 : Int) * 2077102251268104057285421416050497028914657560358597033468689693745316247770938675154562838624801 * 1200506370840577297035049 := rfl
  have hBridge15 : (q11EdgeS003G028082P01LogP4 * (q11EdgeS003G028082P01LogY ^ 2)) = N3.frac (688842125752572798432195497779178222005298851615499899153462841712867836559374726222806323109449) (2493574485534664494630351405695450395391556530861922789075538850832939497439750023439970918216662758215744694673857650249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2493574485534664494630351405695450395391556530861922789075538850832939497439750023439970918216662758215744694673857650249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2493574485534664494630351405695450395391556530861922789075538850832939497439750023439970918216662758215744694673857650249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (688842125752572798432195497779178222005298851615499899153462841712867836559374726222806323109449 : Int) * 2493574485534664494630351405695450395391556530861922789075538850832939497439750023439970918216662758215744694673857650249 = (688842125752572798432195497779178222005298851615499899153462841712867836559374726222806323109449 : Int) * 2493574485534664494630351405695450395391556530861922789075538850832939497439750023439970918216662758215744694673857650249 := rfl
  have hBridge19 : (q11EdgeS003G028082P01LogP4 * (q11EdgeS003G028082P01LogY ^ 2)) = q11EdgeS003G028082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P01LogY ^ 2) 4 q11EdgeS003G028082P01LogP4 q11EdgeS003G028082P01LogP5 q11EdgeS003G028082P01LogP4_exact hBridge19
theorem q11EdgeS003G028082P01LogP6_exact : (q11EdgeS003G028082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G028082P01LogP6 := by
  have hBridge1 : q11EdgeS003G028082P01LogP6 = N3.frac (10133130550897619885593407445093978569223198674987218077335882241601298249588895070840698787869262229654092211830961) (2993552056049879682622858830717598734318513544488875584976041604721420780386965636852621591438475876144489322623802212900901782142699833736577201) := rfl
  have hBridge2 : q11EdgeS003G028082P01LogP5 = N3.frac (688842125752572798432195497779178222005298851615499899153462841712867836559374726222806323109449) (2493574485534664494630351405695450395391556530861922789075538850832939497439750023439970918216662758215744694673857650249) := rfl
  have hBridge3 : q11EdgeS003G028082P01LogY = N3.frac (-3835411533) (1095676216243) := rfl
  have hInt4 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3835411533 : Int) * (-3835411533 : Int) * (1200506370840577297035049 : Int) = (14710381627469410089 : Int) * 1095676216243 * 1095676216243 := rfl
  have hBridge8 : (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) = N3.frac (14710381627469410089) (1200506370840577297035049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P01LogY ^ 2) = (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) := pow_two q11EdgeS003G028082P01LogY
  have hBridge10 : (q11EdgeS003G028082P01LogY ^ 2) = N3.frac (14710381627469410089) (1200506370840577297035049) := hBridge9.trans hBridge8
  have hInt11 : (2493574485534664494630351405695450395391556530861922789075538850832939497439750023439970918216662758215744694673857650249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2993552056049879682622858830717598734318513544488875584976041604721420780386965636852621591438475876144489322623802212900901782142699833736577201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (688842125752572798432195497779178222005298851615499899153462841712867836559374726222806323109449 : Int) * (14710381627469410089 : Int) * (2993552056049879682622858830717598734318513544488875584976041604721420780386965636852621591438475876144489322623802212900901782142699833736577201 : Int) = (10133130550897619885593407445093978569223198674987218077335882241601298249588895070840698787869262229654092211830961 : Int) * 2493574485534664494630351405695450395391556530861922789075538850832939497439750023439970918216662758215744694673857650249 * 1200506370840577297035049 := rfl
  have hBridge15 : (q11EdgeS003G028082P01LogP5 * (q11EdgeS003G028082P01LogY ^ 2)) = N3.frac (10133130550897619885593407445093978569223198674987218077335882241601298249588895070840698787869262229654092211830961) (2993552056049879682622858830717598734318513544488875584976041604721420780386965636852621591438475876144489322623802212900901782142699833736577201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2993552056049879682622858830717598734318513544488875584976041604721420780386965636852621591438475876144489322623802212900901782142699833736577201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2993552056049879682622858830717598734318513544488875584976041604721420780386965636852621591438475876144489322623802212900901782142699833736577201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10133130550897619885593407445093978569223198674987218077335882241601298249588895070840698787869262229654092211830961 : Int) * 2993552056049879682622858830717598734318513544488875584976041604721420780386965636852621591438475876144489322623802212900901782142699833736577201 = (10133130550897619885593407445093978569223198674987218077335882241601298249588895070840698787869262229654092211830961 : Int) * 2993552056049879682622858830717598734318513544488875584976041604721420780386965636852621591438475876144489322623802212900901782142699833736577201 := rfl
  have hBridge19 : (q11EdgeS003G028082P01LogP5 * (q11EdgeS003G028082P01LogY ^ 2)) = q11EdgeS003G028082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P01LogY ^ 2) 5 q11EdgeS003G028082P01LogP5 q11EdgeS003G028082P01LogP6 q11EdgeS003G028082P01LogP5_exact hBridge19
def q11EdgeS003G028082P01LogPositive : QI := ⟨((1516549063369 : Rat) / 1099511627776), ((1516549063371 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G028082P01LogPositive_exact : logPos q11EdgeS003G028082P01LogArgument q11EdgeS003G028082P01LogK = q11EdgeS003G028082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G028082P01LogArgument q11EdgeS003G028082P01LogK q11EdgeS003G028082P01LogDown q11EdgeS003G028082P01LogUp q11EdgeS003G028082P01LogY q11EdgeS003G028082P01LogH0 q11EdgeS003G028082P01LogP6 q11EdgeS003G028082P01LogPositive
    q11EdgeS003G028082P01LogDown_exact q11EdgeS003G028082P01LogUp_exact q11EdgeS003G028082P01LogY_exact q11EdgeS003G028082P01LogH0_exact q11EdgeS003G028082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P01LogDown = N3.frac (545920402355) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G028082P01LogUp = N3.frac (1091840804711) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G028082P01LogY = N3.frac (-3835411533) (1095676216243) := rfl
  have hBridge7 : q11EdgeS003G028082P01LogH0 = N3.frac (137147156882916284445707934439772988471113566537208978890835640130293254420109112379794544996733167981161244692606862714164) (137146596704406547204669327313249771746535609197405753399154636795811672359186251289198400501916451701865958207062170763695) := rfl
  have hBridge8 : q11EdgeS003G028082P01LogP6 = N3.frac (10133130550897619885593407445093978569223198674987218077335882241601298249588895070840698787869262229654092211830961) (2993552056049879682622858830717598734318513544488875584976041604721420780386965636852621591438475876144489322623802212900901782142699833736577201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (545920402355 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545920402354 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G028082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1095676216243 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1095676216242 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-3835411533 : Int) * 1 < (0 : Int) * 1095676216243 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3835411532 rfl
  have hBridge16 : q11EdgeS003G028082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G028082P01LogY) = N3.frac (3835411533) (1095676216243) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-3835411533) (1095676216243))
  have hInt18 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (137146596704406547204669327313249771746535609197405753399154636795811672359186251289198400501916451701865958207062170763695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (150268264147688859166008257052581603107227541929076485935984488119283874560527221035056284198467529870812950991081451583427275273697885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-3835411533 : Int) * (137147156882916284445707934439772988471113566537208978890835640130293254420109112379794544996733167981161244692606862714164 : Int) * (150268264147688859166008257052581603107227541929076485935984488119283874560527221035056284198467529870812950991081451583427275273697885 : Int) = (-526015787226897448036576724099913213883985010449574191269064562163164370674989716739857074050957839798572164626659401088852288053412 : Int) * 1095676216243 * 137146596704406547204669327313249771746535609197405753399154636795811672359186251289198400501916451701865958207062170763695 := rfl
  have hBridge22 : (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogH0) = N3.frac (-526015787226897448036576724099913213883985010449574191269064562163164370674989716739857074050957839798572164626659401088852288053412) (150268264147688859166008257052581603107227541929076485935984488119283874560527221035056284198467529870812950991081451583427275273697885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (150268264147688859166008257052581603107227541929076485935984488119283874560527221035056284198467529870812950991081451583427275273697885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (150268264147688859166008257052581603107227541929076485935984488119283874560527221035056284198467529870812950991081451583427275273697885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-526015787226897448036576724099913213883985010449574191269064562163164370674989716739857074050957839798572164626659401088852288053412 : Int) * (150268264147688859166008257052581603107227541929076485935984488119283874560527221035056284198467529870812950991081451583427275273697885 : Int) = (-1052031574453794896073153448199826427767970020899148382538129124326328741349979433479714148101915679597144329253318802177704576106824 : Int) * 1 * 150268264147688859166008257052581603107227541929076485935984488119283874560527221035056284198467529870812950991081451583427275273697885 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogH0)) = N3.frac (-1052031574453794896073153448199826427767970020899148382538129124326328741349979433479714148101915679597144329253318802177704576106824) (150268264147688859166008257052581603107227541929076485935984488119283874560527221035056284198467529870812950991081451583427275273697885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2993552056049879682622858830717598734318513544488875584976041604721420780386965636852621591438475876144489322623802212900901782142699833736577201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3279963789899185227531615681620197841688874751609717646352132483268912164745462774342743224742394291500828368167961705561270385380688858912998107981539675843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3835411533 : Int) * (10133130550897619885593407445093978569223198674987218077335882241601298249588895070840698787869262229654092211830961 : Int) * (3279963789899185227531615681620197841688874751609717646352132483268912164745462774342743224742394291500828368167961705561270385380688858912998107981539675843 : Int) = (38864725780307374811455095463681509673253495049196294841400128664167511694245960663429268136772888851816599869901946865873213 : Int) * 1095676216243 * 2993552056049879682622858830717598734318513544488875584976041604721420780386965636852621591438475876144489322623802212900901782142699833736577201 := rfl
  have hBridge32 : ((-q11EdgeS003G028082P01LogY) * q11EdgeS003G028082P01LogP6) = N3.frac (38864725780307374811455095463681509673253495049196294841400128664167511694245960663429268136772888851816599869901946865873213) (3279963789899185227531615681620197841688874751609717646352132483268912164745462774342743224742394291500828368167961705561270385380688858912998107981539675843) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1095676216243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-3835411533 : Int) * (-3835411533 : Int) * (1200506370840577297035049 : Int) = (14710381627469410089 : Int) * 1095676216243 * 1095676216243 := rfl
  have hBridge37 : (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) = N3.frac (14710381627469410089) (1200506370840577297035049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G028082P01LogY ^ 2) = (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogY) := pow_two q11EdgeS003G028082P01LogY
  have hBridge39 : (q11EdgeS003G028082P01LogY ^ 2) = N3.frac (14710381627469410089) (1200506370840577297035049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1200506370840577297035049 - (14710381627469410089 : Int) * 1) * (1200506370840577297035049 : Int) = (1200491660458949827624960 : Int) * 1 * 1200506370840577297035049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G028082P01LogY ^ 2)) = N3.frac (1200491660458949827624960) (1200506370840577297035049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3279963789899185227531615681620197841688874751609717646352132483268912164745462774342743224742394291500828368167961705561270385380688858912998107981539675843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1200506370840577297035049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3279923598926237775123476851064852350525438668821504988438809017648236929636015442618781021436854345762365581032422194206869286929229387957506035019384094720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1200491660458949827624960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (38864725780307374811455095463681509673253495049196294841400128664167511694245960663429268136772888851816599869901946865873213 : Int) * 1200506370840577297035049 * (3279923598926237775123476851064852350525438668821504988438809017648236929636015442618781021436854345762365581032422194206869286929229387957506035019384094720 : Int) = (38864725780307374811455095463681509673253495049196294841400128664167511694245960663429268136772888851816599869901946865873213 : Int) * 3279963789899185227531615681620197841688874751609717646352132483268912164745462774342743224742394291500828368167961705561270385380688858912998107981539675843 * (1200491660458949827624960 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G028082P01LogY) * q11EdgeS003G028082P01LogP6) / ((1 : Rat) - (q11EdgeS003G028082P01LogY ^ 2))) = N3.frac (38864725780307374811455095463681509673253495049196294841400128664167511694245960663429268136772888851816599869901946865873213) (3279923598926237775123476851064852350525438668821504988438809017648236929636015442618781021436854345762365581032422194206869286929229387957506035019384094720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3279923598926237775123476851064852350525438668821504988438809017648236929636015442618781021436854345762365581032422194206869286929229387957506035019384094720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1639961799463118887561738425532426175262719334410752494219404508824118464818007721309390510718427172881182790516211097103434643464614693978753017509692047360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (38864725780307374811455095463681509673253495049196294841400128664167511694245960663429268136772888851816599869901946865873213 : Int) * (1639961799463118887561738425532426175262719334410752494219404508824118464818007721309390510718427172881182790516211097103434643464614693978753017509692047360 : Int) = (38864725780307374811455095463681509673253495049196294841400128664167511694245960663429268136772888851816599869901946865873213 : Int) * 1 * 3279923598926237775123476851064852350525438668821504988438809017648236929636015442618781021436854345762365581032422194206869286929229387957506035019384094720 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G028082P01LogY) * q11EdgeS003G028082P01LogP6) / ((1 : Rat) - (q11EdgeS003G028082P01LogY ^ 2)))) = N3.frac (38864725780307374811455095463681509673253495049196294841400128664167511694245960663429268136772888851816599869901946865873213) (1639961799463118887561738425532426175262719334410752494219404508824118464818007721309390510718427172881182790516211097103434643464614693978753017509692047360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G028082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G028082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G028082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G028082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1091840804711 : Int) * 549755813888 - (545920402355 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G028082P01LogUp - q11EdgeS003G028082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1091840804710 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (545920402355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1091840804710 : Int) = (1 : Int) * 1099511627776 * (545920402355 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G028082P01LogUp - q11EdgeS003G028082P01LogDown) / q11EdgeS003G028082P01LogDown) = N3.frac (1) (1091840804710) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (150268264147688859166008257052581603107227541929076485935984488119283874560527221035056284198467529870812950991081451583427275273697885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1639961799463118887561738425532426175262719334410752494219404508824118464818007721309390510718427172881182790516211097103434643464614693978753017509692047360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (18039579794094307763179122680856687927889912678518277436413449597065303112998084934403295617902698901693010695678322068137781078110761633766283192606612520960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1052031574453794896073153448199826427767970020899148382538129124326328741349979433479714148101915679597144329253318802177704576106824 : Int) * 1639961799463118887561738425532426175262719334410752494219404508824118464818007721309390510718427172881182790516211097103434643464614693978753017509692047360 - (38864725780307374811455095463681509673253495049196294841400128664167511694245960663429268136772888851816599869901946865873213 : Int) * 150268264147688859166008257052581603107227541929076485935984488119283874560527221035056284198467529870812950991081451583427275273697885) * (18039579794094307763179122680856687927889912678518277436413449597065303112998084934403295617902698901693010695678322068137781078110761633766283192606612520960 : Int) = (-126295513167127953783797190428530917246451601588981475637123969069525461252861828842315884577656899269427971627535051155644222277923616414384267435841478047 : Int) * 150268264147688859166008257052581603107227541929076485935984488119283874560527221035056284198467529870812950991081451583427275273697885 * 1639961799463118887561738425532426175262719334410752494219404508824118464818007721309390510718427172881182790516211097103434643464614693978753017509692047360 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082P01LogY) * q11EdgeS003G028082P01LogP6) / ((1 : Rat) - (q11EdgeS003G028082P01LogY ^ 2))))) = N3.frac (-126295513167127953783797190428530917246451601588981475637123969069525461252861828842315884577656899269427971627535051155644222277923616414384267435841478047) (18039579794094307763179122680856687927889912678518277436413449597065303112998084934403295617902698901693010695678322068137781078110761633766283192606612520960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G028082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (18039579794094307763179122680856687927889912678518277436413449597065303112998084934403295617902698901693010695678322068137781078110761633766283192606612520960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1720388392838888908689415233693760674275389926769092315331788024622469245242889874878243982115049257439900464599449354947832210360599673630359954128896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-126295513167127953783797190428530917246451601588981475637123969069525461252861828842315884577656899269427971627535051155644222277923616414384267435841478047 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 18039579794094307763179122680856687927889912678518277436413449597065303112998084934403295617902698901693010695678322068137781078110761633766283192606612520960) * (1720388392838888908689415233693760674275389926769092315331788024622469245242889874878243982115049257439900464599449354947832210360599673630359954128896000000000000000000000 : Int) = (2372920249210179174950526511311978678104517209469380490183845143502343554565902353291240192621170868204868420546222408718402322722179704410674688174351397815469960710367889 : Int) * 18039579794094307763179122680856687927889912678518277436413449597065303112998084934403295617902698901693010695678322068137781078110761633766283192606612520960 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082P01LogY) * q11EdgeS003G028082P01LogP6) / ((1 : Rat) - (q11EdgeS003G028082P01LogY ^ 2))))) + ((q11EdgeS003G028082P01LogK : Rat) * L2.lo)) = N3.frac (2372920249210179174950526511311978678104517209469380490183845143502343554565902353291240192621170868204868420546222408718402322722179704410674688174351397815469960710367889) (1720388392838888908689415233693760674275389926769092315331788024622469245242889874878243982115049257439900464599449354947832210360599673630359954128896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (150268264147688859166008257052581603107227541929076485935984488119283874560527221035056284198467529870812950991081451583427275273697885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1639961799463118887561738425532426175262719334410752494219404508824118464818007721309390510718427172881182790516211097103434643464614693978753017509692047360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (18039579794094307763179122680856687927889912678518277436413449597065303112998084934403295617902698901693010695678322068137781078110761633766283192606612520960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1052031574453794896073153448199826427767970020899148382538129124326328741349979433479714148101915679597144329253318802177704576106824 : Int) * 1639961799463118887561738425532426175262719334410752494219404508824118464818007721309390510718427172881182790516211097103434643464614693978753017509692047360 + (38864725780307374811455095463681509673253495049196294841400128664167511694245960663429268136772888851816599869901946865873213 : Int) * 150268264147688859166008257052581603107227541929076485935984488119283874560527221035056284198467529870812950991081451583427275273697885) * (18039579794094307763179122680856687927889912678518277436413449597065303112998084934403295617902698901693010695678322068137781078110761633766283192606612520960 : Int) = (-126295513167127953783797190427675893279284839343129463536922975856713884361779510355805081747045214012154560492939607256635218723183651217246424604792267361 : Int) * 150268264147688859166008257052581603107227541929076485935984488119283874560527221035056284198467529870812950991081451583427275273697885 * 1639961799463118887561738425532426175262719334410752494219404508824118464818007721309390510718427172881182790516211097103434643464614693978753017509692047360 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P01LogY) * q11EdgeS003G028082P01LogP6) / ((1 : Rat) - (q11EdgeS003G028082P01LogY ^ 2))))) = N3.frac (-126295513167127953783797190427675893279284839343129463536922975856713884361779510355805081747045214012154560492939607256635218723183651217246424604792267361) (18039579794094307763179122680856687927889912678518277436413449597065303112998084934403295617902698901693010695678322068137781078110761633766283192606612520960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (18039579794094307763179122680856687927889912678518277436413449597065303112998084934403295617902698901693010695678322068137781078110761633766283192606612520960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1091840804710 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3607915958818861552635824536171337585577982535703655487282689919413060622599616986880659123580539780338602139135664413627556215622152326753256638521322504192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-126295513167127953783797190427675893279284839343129463536922975856713884361779510355805081747045214012154560492939607256635218723183651217246424604792267361 : Int) * 1091840804710 + (1 : Int) * 18039579794094307763179122680856687927889912678518277436413449597065303112998084934403295617902698901693010695678322068137781078110761633766283192606612520960) * (3607915958818861552635824536171337585577982535703655487282689919413060622599616986880659123580539780338602139135664413627556215622152326753256638521322504192 : Int) = (-25259102630121156682437451709335215525454155259515906025447431607425171363053503155691546720668793150454210074329132436594522158854829121427284971854484397 : Int) * 18039579794094307763179122680856687927889912678518277436413449597065303112998084934403295617902698901693010695678322068137781078110761633766283192606612520960 * 1091840804710 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P01LogY) * q11EdgeS003G028082P01LogP6) / ((1 : Rat) - (q11EdgeS003G028082P01LogY ^ 2))))) + ((q11EdgeS003G028082P01LogUp - q11EdgeS003G028082P01LogDown) / q11EdgeS003G028082P01LogDown)) = N3.frac (-25259102630121156682437451709335215525454155259515906025447431607425171363053503155691546720668793150454210074329132436594522158854829121427284971854484397) (3607915958818861552635824536171337585577982535703655487282689919413060622599616986880659123580539780338602139135664413627556215622152326753256638521322504192) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G028082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3607915958818861552635824536171337585577982535703655487282689919413060622599616986880659123580539780338602139135664413627556215622152326753256638521322504192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1720388392838888908689415233693760674275389926769092315331788024622469245242889874878243982115049257439900464599449354947832210360599673630359954128896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-25259102630121156682437451709335215525454155259515906025447431607425171363053503155691546720668793150454210074329132436594522158854829121427284971854484397 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3607915958818861552635824536171337585577982535703655487282689919413060622599616986880659123580539780338602139135664413627556215622152326753256638521322504192) * (1720388392838888908689415233693760674275389926769092315331788024622469245242889874878243982115049257439900464599449354947832210360599673630359954128896000000000000000000000 : Int) = (2372920249211754851907436558029626560103107590200306557666380184967095385554826495390428878725021147382149181548924624559319684255822102762680017757785557984073148880344431 : Int) * 3607915958818861552635824536171337585577982535703655487282689919413060622599616986880659123580539780338602139135664413627556215622152326753256638521322504192 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P01LogY) * q11EdgeS003G028082P01LogP6) / ((1 : Rat) - (q11EdgeS003G028082P01LogY ^ 2))))) + ((q11EdgeS003G028082P01LogUp - q11EdgeS003G028082P01LogDown) / q11EdgeS003G028082P01LogDown)) + ((q11EdgeS003G028082P01LogK : Rat) * L2.hi)) = N3.frac (2372920249211754851907436558029626560103107590200306557666380184967095385554826495390428878725021147382149181548924624559319684255822102762680017757785557984073148880344431) (1720388392838888908689415233693760674275389926769092315331788024622469245242889874878243982115049257439900464599449354947832210360599673630359954128896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1720388392838888908689415233693760674275389926769092315331788024622469245242889874878243982115049257439900464599449354947832210360599673630359954128896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1516549063369 : Int) * 1720388392838888908689415233693760674275389926769092315331788024622469245242889874878243982115049257439900464599449354947832210360599673630359954128896000000000000000000000 ≤ (2372920249210179174950526511311978678104517209469380490183845143502343554565902353291240192621170868204868420546222408718402322722179704410674688174351397815469960710367889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 999481606894850738283152978513961033359252837617636017717627646424174880106021198660626449186035725792262658411947382986665430081976828479290007097682975087362914190884864 rfl
  have hInt115 : (2372920249210179174950526511311978678104517209469380490183845143502343554565902353291240192621170868204868420546222408718402322722179704410674688174351397815469960710367889 : Int) * 1099511627776 < ((1516549063369 : Int)+1) * 1720388392838888908689415233693760674275389926769092315331788024622469245242889874878243982115049257439900464599449354947832210360599673630359954128896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 720906785944038170406262255179799640916137089151456297614160378198294365136868676217617532929013531647637806187501971961166780278622845151069947031213024912637085809115135 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082P01LogY) * q11EdgeS003G028082P01LogP6) / ((1 : Rat) - (q11EdgeS003G028082P01LogY ^ 2))))) + ((q11EdgeS003G028082P01LogK : Rat) * L2.lo))) = N3.frac (1516549063369) 1099511627776 := root129_rdn_cert (1516549063369 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1720388392838888908689415233693760674275389926769092315331788024622469245242889874878243982115049257439900464599449354947832210360599673630359954128896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1516549063371 : Int)-1) * 1720388392838888908689415233693760674275389926769092315331788024622469245242889874878243982115049257439900464599449354947832210360599673630359954128896000000000000000000000 < (2372920249211754851907436558029626560103107590200306557666380184967095385554826495390428878725021147382149181548924624559319684255822102762680017757785557984073148880344431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1011568349797261507322966347089078013999968032481069594254780640310128941326413230789514306274994075801497467661638872993074418023376918957991504073181008081497180346515455 rfl
  have hInt119 : (2372920249211754851907436558029626560103107590200306557666380184967095385554826495390428878725021147382149181548924624559319684255822102762680017757785557984073148880344431 : Int) * 1099511627776 ≤ (1516549063371 : Int) * 1720388392838888908689415233693760674275389926769092315331788024622469245242889874878243982115049257439900464599449354947832210360599673630359954128896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 708820043041627401366448886604682660275421894288022721077007384312340303916476644088729675840055181638402996937810481954757792337222754672368450055714991918502819653484544 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P01LogY) * q11EdgeS003G028082P01LogP6) / ((1 : Rat) - (q11EdgeS003G028082P01LogY ^ 2))))) + ((q11EdgeS003G028082P01LogUp - q11EdgeS003G028082P01LogDown) / q11EdgeS003G028082P01LogDown)) + ((q11EdgeS003G028082P01LogK : Rat) * L2.hi))) = N3.frac (1516549063371) 1099511627776 := root129_rup_cert (1516549063371 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G028082P01LogPositive.lo = N3.frac (1516549063369) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G028082P01LogPositive.hi = N3.frac (1516549063371) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1516549063369 : Int) * 1099511627776 = (1516549063369 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082P01LogY) * q11EdgeS003G028082P01LogP6) / ((1 : Rat) - (q11EdgeS003G028082P01LogY ^ 2))))) + ((q11EdgeS003G028082P01LogK : Rat) * L2.lo))) = q11EdgeS003G028082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1516549063371 : Int) * 1099511627776 = (1516549063371 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G028082P01LogY * q11EdgeS003G028082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P01LogY) * q11EdgeS003G028082P01LogP6) / ((1 : Rat) - (q11EdgeS003G028082P01LogY ^ 2))))) + ((q11EdgeS003G028082P01LogUp - q11EdgeS003G028082P01LogDown) / q11EdgeS003G028082P01LogDown)) + ((q11EdgeS003G028082P01LogK : Rat) * L2.hi))) = q11EdgeS003G028082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G028082P01LogValue : QI := ⟨((1516549063369 : Rat) / 1099511627776), ((1516549063371 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G028082P01LogValue_exact : logI q11EdgeS003G028082P01LogArgument = q11EdgeS003G028082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G028082P01LogArgument q11EdgeS003G028082P01LogK q11EdgeS003G028082P01LogPositive q11EdgeS003G028082P01LogValue q11EdgeS003G028082P01LogK_exact q11EdgeS003G028082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P01LogArgument = N3.frac (42239441837915550952643687311200148905089) (10634049682701469734284401688778006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10634049682701469734284401688778006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10634049682701469734284401688778006249999 rfl
  have hInt7 : (0 : Int) * 10634049682701469734284401688778006250000 < (42239441837915550952643687311200148905089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42239441837915550952643687311200148905088 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G028082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082P01LogPositive.lo = N3.frac (1516549063369) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G028082P01LogPositive.hi = N3.frac (1516549063371) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G028082P01LogValue.lo = N3.frac (1516549063369) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G028082P01LogValue.hi = N3.frac (1516549063371) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1516549063369 : Int) * 1099511627776 = (1516549063369 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G028082P01LogPositive.lo = q11EdgeS003G028082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1516549063371 : Int) * 1099511627776 = (1516549063371 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G028082P01LogPositive.hi = q11EdgeS003G028082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G028082P01AtanMagnitude : Rat := ((201500573123509262783 : Rat) / 40459373065000000000)
def q11EdgeS003G028082P01AtanReduced : Rat := ((40459373065000000000 : Rat) / 201500573123509262783)
def q11EdgeS003G028082P01AtanRatio : Rat := ((-39663080863509262783 : Rat) / 846461665559037051132)
def q11EdgeS003G028082P01AtanDown : Rat := ((-12880092619 : Rat) / 274877906944)
def q11EdgeS003G028082P01AtanUp : Rat := ((-51520370475 : Rat) / 1099511627776)
def q11EdgeS003G028082P01AtanIndex : Nat := 1
theorem q11EdgeS003G028082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G028082P01AtanArgument = q11EdgeS003G028082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G028082P01AtanArgument = N3.frac (201500573123509262783) (40459373065000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40459373065000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40459373064999999999 rfl
  have hInt5 : (0 : Int) * 40459373065000000000 ≤ (201500573123509262783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201500573123509262783 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G028082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G028082P01AtanMagnitude = N3.frac (201500573123509262783) (40459373065000000000) := rfl
  have hInt8 : (40459373065000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40459373065000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (201500573123509262783 : Int) * 40459373065000000000 = (201500573123509262783 : Int) * 40459373065000000000 := rfl
  have hBridge11 : q11EdgeS003G028082P01AtanArgument = q11EdgeS003G028082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G028082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G028082P01AtanMagnitude = q11EdgeS003G028082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G028082P01AtanMagnitude = N3.frac (201500573123509262783) (40459373065000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40459373065000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40459373064999999999 rfl
  have hInt5 : (1 : Int) * 40459373065000000000 < (201500573123509262783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161041200058509262782 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G028082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (40459373065000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (201500573123509262783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (201500573123509262783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 40459373065000000000 * (201500573123509262783 : Int) = (40459373065000000000 : Int) * 1 * (201500573123509262783 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G028082P01AtanMagnitude) = N3.frac (40459373065000000000) (201500573123509262783) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G028082P01AtanReduced = N3.frac (40459373065000000000) (201500573123509262783) := rfl
  have hInt14 : (201500573123509262783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (201500573123509262783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (40459373065000000000 : Int) * 201500573123509262783 = (40459373065000000000 : Int) * 201500573123509262783 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G028082P01AtanMagnitude) = q11EdgeS003G028082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G028082P01AtanIndex_exact : atIdx q11EdgeS003G028082P01AtanReduced = q11EdgeS003G028082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G028082P01AtanReduced = N3.frac (40459373065000000000) (201500573123509262783) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (201500573123509262783 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201500573123509262782 rfl
  have hInt12 : (1 : Int) * 201500573123509262783 ≤ (40459373065000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122174411396490737217 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G028082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (201500573123509262783 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201500573123509262782 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (40459373065000000000 : Int) * 8 < (3 : Int) * 201500573123509262783 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280826734850527788348 rfl
  have hBridge25 : q11EdgeS003G028082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G028082P01AtanIndex]
theorem q11EdgeS003G028082P01AtanRatio_exact : (q11EdgeS003G028082P01AtanReduced - (q11EdgeS003G028082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G028082P01AtanReduced * ((q11EdgeS003G028082P01AtanIndex : Rat) / 4)) = q11EdgeS003G028082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G028082P01AtanReduced = N3.frac (40459373065000000000) (201500573123509262783) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G028082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G028082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G028082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G028082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (201500573123509262783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (806002292494037051132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((40459373065000000000 : Int) * 4 - (1 : Int) * 201500573123509262783) * (806002292494037051132 : Int) = (-39663080863509262783 : Int) * 201500573123509262783 * 4 := rfl
  have hBridge16 : (q11EdgeS003G028082P01AtanReduced - ((q11EdgeS003G028082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-39663080863509262783) (806002292494037051132) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (201500573123509262783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (201500573123509262783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40459373065000000000 : Int) * (1 : Int) * (201500573123509262783 : Int) = (10114843266250000000 : Int) * 201500573123509262783 * 4 := rfl
  have hBridge22 : (q11EdgeS003G028082P01AtanReduced * ((q11EdgeS003G028082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (10114843266250000000) (201500573123509262783) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (201500573123509262783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (201500573123509262783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 201500573123509262783 + (10114843266250000000 : Int) * 1) * (201500573123509262783 : Int) = (211615416389759262783 : Int) * 1 * 201500573123509262783 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G028082P01AtanReduced * ((q11EdgeS003G028082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (211615416389759262783) (201500573123509262783) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (806002292494037051132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (201500573123509262783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (846461665559037051132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (211615416389759262783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-39663080863509262783 : Int) * 201500573123509262783 * (846461665559037051132 : Int) = (-39663080863509262783 : Int) * 806002292494037051132 * (211615416389759262783 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082P01AtanReduced - ((q11EdgeS003G028082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082P01AtanReduced * ((q11EdgeS003G028082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-39663080863509262783) (846461665559037051132) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G028082P01AtanRatio = N3.frac (-39663080863509262783) (846461665559037051132) := rfl
  have hInt35 : (846461665559037051132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (846461665559037051132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-39663080863509262783 : Int) * 846461665559037051132 = (-39663080863509262783 : Int) * 846461665559037051132 := rfl
  have hBridge38 : ((q11EdgeS003G028082P01AtanReduced - ((q11EdgeS003G028082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082P01AtanReduced * ((q11EdgeS003G028082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G028082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G028082P01AtanDown_exact : rdn q11EdgeS003G028082P01AtanRatio = q11EdgeS003G028082P01AtanDown := by
  have hBridge1 : q11EdgeS003G028082P01AtanRatio = N3.frac (-39663080863509262783) (846461665559037051132) := rfl
  have hInt2 : 0 < (846461665559037051132 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-51520370476 : Int) * 846461665559037051132 ≤ (-39663080863509262783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 485413321941129318224 rfl
  have hInt4 : (-39663080863509262783 : Int) * 1099511627776 < ((-51520370476 : Int)+1) * 846461665559037051132 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361048343617907732907 rfl
  have hBridge5 : (rdn q11EdgeS003G028082P01AtanRatio) = N3.frac (-51520370476) 1099511627776 := root129_rdn_cert (-51520370476 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082P01AtanDown = N3.frac (-12880092619) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-51520370476 : Int) * 274877906944 = (-12880092619 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G028082P01AtanRatio) = q11EdgeS003G028082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G028082P01AtanUp_exact : rup q11EdgeS003G028082P01AtanRatio = q11EdgeS003G028082P01AtanUp := by
  have hBridge1 : q11EdgeS003G028082P01AtanRatio = N3.frac (-39663080863509262783) (846461665559037051132) := rfl
  have hInt2 : 0 < (846461665559037051132 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-51520370475 : Int)-1) * 846461665559037051132 < (-39663080863509262783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 485413321941129318223 rfl
  have hInt4 : (-39663080863509262783 : Int) * 1099511627776 ≤ (-51520370475 : Int) * 846461665559037051132 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361048343617907732908 rfl
  have hBridge5 : (rup q11EdgeS003G028082P01AtanRatio) = N3.frac (-51520370475) 1099511627776 := root129_rup_cert (-51520370475 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082P01AtanUp = N3.frac (-51520370475) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-51520370475 : Int) * 1099511627776 = (-51520370475 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G028082P01AtanRatio) = q11EdgeS003G028082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G028082P01AtanH0 : Rat := ((8526760092065346104389264375354210135822500977471613178577354070550995236229973462292466470184454117109216021468688253 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G028082P01AtanH1 : Rat := ((37594910645644283656236436841020764968681137226171054683547349868331690447828429747824347659867 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G028082P01AtanH2 : Rat := ((298463871714912006621723421430302616602222921398367072638657121379608333 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G028082P01AtanH3 : Rat := ((564226640062452610547640200949337596687138373135 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G028082P01AtanH4 : Rat := ((829643429912191393098047 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G028082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082P01AtanP1 : Rat := ((165896785874018279161 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G028082P01AtanP2 : Rat := ((27521743563329870851992747077555726863921 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G028082P01AtanP3 : Rat := ((4565768798805376417542709528531714473440994593669771637050281 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G028082P01AtanP4 : Rat := ((757446368765689176964014239987807196030395605382091799302386731365117469651494241 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G028082P01AtanP5 : Rat := ((125657918050174224552961897178485781478149912307356683345243905872933880590377520235332823911121811801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G028082P01AtanP6 : Rat := ((20846244724144689840371677169428714192979582199061278892097952323204816772401464383249777863250284826058279344362522178961 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G028082P01AtanH6_exact : hsum (-q11EdgeS003G028082P01AtanDown ^ 2) 6 0 = q11EdgeS003G028082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G028082P01AtanDown = N3.frac (-12880092619) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12880092619 : Int) * (-12880092619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165896785874018279161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P01AtanDown ^ 2) = (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) := pow_two q11EdgeS003G028082P01AtanDown
  have hBridge8 : (q11EdgeS003G028082P01AtanDown ^ 2) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P01AtanDown ^ 2)) = N3.frac (-165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G028082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G028082P01AtanH5_exact : hsum (-q11EdgeS003G028082P01AtanDown ^ 2) 5 1 = q11EdgeS003G028082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G028082P01AtanDown = N3.frac (-12880092619) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12880092619 : Int) * (-12880092619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165896785874018279161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P01AtanDown ^ 2) = (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) := pow_two q11EdgeS003G028082P01AtanDown
  have hBridge8 : (q11EdgeS003G028082P01AtanDown ^ 2) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P01AtanDown ^ 2)) = N3.frac (-165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-165896785874018279161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P01AtanDown ^ 2)) * q11EdgeS003G028082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082P01AtanDown ^ 2)) * q11EdgeS003G028082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082P01AtanDown ^ 2)) * q11EdgeS003G028082P01AtanH6)) = q11EdgeS003G028082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P01AtanDown ^ 2) 5 0 q11EdgeS003G028082P01AtanH6 q11EdgeS003G028082P01AtanH5 q11EdgeS003G028082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_74a45fdab67db4ed : q11EdgeS003G028082P01AtanH4 = N3.frac (829643429912191393098047) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G028082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P01AtanH4_exact : hsum (-q11EdgeS003G028082P01AtanDown ^ 2) 4 2 = q11EdgeS003G028082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G028082P01AtanDown = N3.frac (-12880092619) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12880092619 : Int) * (-12880092619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165896785874018279161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P01AtanDown ^ 2) = (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) := pow_two q11EdgeS003G028082P01AtanDown
  have hBridge8 : (q11EdgeS003G028082P01AtanDown ^ 2) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P01AtanDown ^ 2)) = N3.frac (-165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P01AtanH4 = N3.frac (829643429912191393098047) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_74a45fdab67db4ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-165896785874018279161 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-165896785874018279161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P01AtanDown ^ 2)) * q11EdgeS003G028082P01AtanH5) = N3.frac (-165896785874018279161) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-165896785874018279161 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829643429912191393098047 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082P01AtanDown ^ 2)) * q11EdgeS003G028082P01AtanH5)) = N3.frac (829643429912191393098047) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829643429912191393098047 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829643429912191393098047 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082P01AtanDown ^ 2)) * q11EdgeS003G028082P01AtanH5)) = q11EdgeS003G028082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P01AtanDown ^ 2) 4 1 q11EdgeS003G028082P01AtanH5 q11EdgeS003G028082P01AtanH4 q11EdgeS003G028082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ad69ea97f23b8fbd : q11EdgeS003G028082P01AtanH3 = N3.frac (564226640062452610547640200949337596687138373135) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G028082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P01AtanH3_exact : hsum (-q11EdgeS003G028082P01AtanDown ^ 2) 3 3 = q11EdgeS003G028082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G028082P01AtanDown = N3.frac (-12880092619) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12880092619 : Int) * (-12880092619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165896785874018279161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P01AtanDown ^ 2) = (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) := pow_two q11EdgeS003G028082P01AtanDown
  have hBridge8 : (q11EdgeS003G028082P01AtanDown ^ 2) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P01AtanDown ^ 2)) = N3.frac (-165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P01AtanH3 = N3.frac (564226640062452610547640200949337596687138373135) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ad69ea97f23b8fbd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P01AtanH4 = N3.frac (829643429912191393098047) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_74a45fdab67db4ed
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-165896785874018279161 : Int) * (829643429912191393098047 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-137635178443928907348720421808925331489898567 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P01AtanDown ^ 2)) * q11EdgeS003G028082P01AtanH4) = N3.frac (-137635178443928907348720421808925331489898567) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-137635178443928907348720421808925331489898567 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564226640062452610547640200949337596687138373135 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082P01AtanDown ^ 2)) * q11EdgeS003G028082P01AtanH4)) = N3.frac (564226640062452610547640200949337596687138373135) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564226640062452610547640200949337596687138373135 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564226640062452610547640200949337596687138373135 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082P01AtanDown ^ 2)) * q11EdgeS003G028082P01AtanH4)) = q11EdgeS003G028082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P01AtanDown ^ 2) 3 2 q11EdgeS003G028082P01AtanH4 q11EdgeS003G028082P01AtanH3 q11EdgeS003G028082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_02164bd9edb67079 : q11EdgeS003G028082P01AtanH2 = N3.frac (298463871714912006621723421430302616602222921398367072638657121379608333) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G028082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P01AtanH2_exact : hsum (-q11EdgeS003G028082P01AtanDown ^ 2) 2 4 = q11EdgeS003G028082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G028082P01AtanDown = N3.frac (-12880092619) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12880092619 : Int) * (-12880092619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165896785874018279161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P01AtanDown ^ 2) = (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) := pow_two q11EdgeS003G028082P01AtanDown
  have hBridge8 : (q11EdgeS003G028082P01AtanDown ^ 2) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P01AtanDown ^ 2)) = N3.frac (-165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P01AtanH2 = N3.frac (298463871714912006621723421430302616602222921398367072638657121379608333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_02164bd9edb67079
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P01AtanH3 = N3.frac (564226640062452610547640200949337596687138373135) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ad69ea97f23b8fbd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-165896785874018279161 : Int) * (564226640062452610547640200949337596687138373135 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-93603386090857484308888370914209661413147191752559006363941812739735 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P01AtanDown ^ 2)) * q11EdgeS003G028082P01AtanH3) = N3.frac (-93603386090857484308888370914209661413147191752559006363941812739735) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-93603386090857484308888370914209661413147191752559006363941812739735 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298463871714912006621723421430302616602222921398367072638657121379608333 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082P01AtanDown ^ 2)) * q11EdgeS003G028082P01AtanH3)) = N3.frac (298463871714912006621723421430302616602222921398367072638657121379608333) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298463871714912006621723421430302616602222921398367072638657121379608333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298463871714912006621723421430302616602222921398367072638657121379608333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082P01AtanDown ^ 2)) * q11EdgeS003G028082P01AtanH3)) = q11EdgeS003G028082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P01AtanDown ^ 2) 2 3 q11EdgeS003G028082P01AtanH3 q11EdgeS003G028082P01AtanH2 q11EdgeS003G028082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_da59fd625153ad16 : q11EdgeS003G028082P01AtanH1 = N3.frac (37594910645644283656236436841020764968681137226171054683547349868331690447828429747824347659867) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G028082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P01AtanH1_exact : hsum (-q11EdgeS003G028082P01AtanDown ^ 2) 1 5 = q11EdgeS003G028082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G028082P01AtanDown = N3.frac (-12880092619) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12880092619 : Int) * (-12880092619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165896785874018279161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P01AtanDown ^ 2) = (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) := pow_two q11EdgeS003G028082P01AtanDown
  have hBridge8 : (q11EdgeS003G028082P01AtanDown ^ 2) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P01AtanDown ^ 2)) = N3.frac (-165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P01AtanH1 = N3.frac (37594910645644283656236436841020764968681137226171054683547349868331690447828429747824347659867) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_da59fd625153ad16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P01AtanH2 = N3.frac (298463871714912006621723421430302616602222921398367072638657121379608333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_02164bd9edb67079
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-165896785874018279161 : Int) * (298463871714912006621723421430302616602222921398367072638657121379608333 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-49514197017019218004439480784543447549998688775447228208525635737275971798032582444835848613 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P01AtanDown ^ 2)) * q11EdgeS003G028082P01AtanH2) = N3.frac (-49514197017019218004439480784543447549998688775447228208525635737275971798032582444835848613) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-49514197017019218004439480784543447549998688775447228208525635737275971798032582444835848613 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37594910645644283656236436841020764968681137226171054683547349868331690447828429747824347659867 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082P01AtanDown ^ 2)) * q11EdgeS003G028082P01AtanH2)) = N3.frac (37594910645644283656236436841020764968681137226171054683547349868331690447828429747824347659867) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37594910645644283656236436841020764968681137226171054683547349868331690447828429747824347659867 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37594910645644283656236436841020764968681137226171054683547349868331690447828429747824347659867 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082P01AtanDown ^ 2)) * q11EdgeS003G028082P01AtanH2)) = q11EdgeS003G028082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P01AtanDown ^ 2) 1 4 q11EdgeS003G028082P01AtanH2 q11EdgeS003G028082P01AtanH1 q11EdgeS003G028082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0f24b145a06541e9 : q11EdgeS003G028082P01AtanH0 = N3.frac (8526760092065346104389264375354210135822500977471613178577354070550995236229973462292466470184454117109216021468688253) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G028082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P01AtanH0_exact : hsum (-q11EdgeS003G028082P01AtanDown ^ 2) 0 6 = q11EdgeS003G028082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G028082P01AtanDown = N3.frac (-12880092619) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12880092619 : Int) * (-12880092619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165896785874018279161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P01AtanDown ^ 2) = (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) := pow_two q11EdgeS003G028082P01AtanDown
  have hBridge8 : (q11EdgeS003G028082P01AtanDown ^ 2) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P01AtanDown ^ 2)) = N3.frac (-165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P01AtanH0 = N3.frac (8526760092065346104389264375354210135822500977471613178577354070550995236229973462292466470184454117109216021468688253) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0f24b145a06541e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P01AtanH1 = N3.frac (37594910645644283656236436841020764968681137226171054683547349868331690447828429747824347659867) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_da59fd625153ad16
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-165896785874018279161 : Int) * (37594910645644283656236436841020764968681137226171054683547349868331690447828429747824347659867 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-6236874841333300019915246333141228840080058288560115450198219805968884909891210741935565639060426352969352682131587 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P01AtanDown ^ 2)) * q11EdgeS003G028082P01AtanH1) = N3.frac (-6236874841333300019915246333141228840080058288560115450198219805968884909891210741935565639060426352969352682131587) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-6236874841333300019915246333141228840080058288560115450198219805968884909891210741935565639060426352969352682131587 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8526760092065346104389264375354210135822500977471613178577354070550995236229973462292466470184454117109216021468688253 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082P01AtanDown ^ 2)) * q11EdgeS003G028082P01AtanH1)) = N3.frac (8526760092065346104389264375354210135822500977471613178577354070550995236229973462292466470184454117109216021468688253) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8526760092065346104389264375354210135822500977471613178577354070550995236229973462292466470184454117109216021468688253 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8526760092065346104389264375354210135822500977471613178577354070550995236229973462292466470184454117109216021468688253 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082P01AtanDown ^ 2)) * q11EdgeS003G028082P01AtanH1)) = q11EdgeS003G028082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P01AtanDown ^ 2) 0 5 q11EdgeS003G028082P01AtanH1 q11EdgeS003G028082P01AtanH0 q11EdgeS003G028082P01AtanH1_exact hBridge33
theorem q11EdgeS003G028082P01AtanP0_exact : (q11EdgeS003G028082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G028082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G028082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eb5a9a89e003083b : q11EdgeS003G028082P01AtanP1 = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G028082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P01AtanP1_exact : (q11EdgeS003G028082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G028082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G028082P01AtanP1 = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_eb5a9a89e003083b
  have hBridge2 : q11EdgeS003G028082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082P01AtanDown = N3.frac (-12880092619) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12880092619 : Int) * (-12880092619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165896785874018279161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P01AtanDown ^ 2) = (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) := pow_two q11EdgeS003G028082P01AtanDown
  have hBridge10 : (q11EdgeS003G028082P01AtanDown ^ 2) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (165896785874018279161 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165896785874018279161 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P01AtanP0 * (q11EdgeS003G028082P01AtanDown ^ 2)) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (165896785874018279161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (165896785874018279161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P01AtanP0 * (q11EdgeS003G028082P01AtanDown ^ 2)) = q11EdgeS003G028082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P01AtanDown ^ 2) 0 q11EdgeS003G028082P01AtanP0 q11EdgeS003G028082P01AtanP1 q11EdgeS003G028082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b2906f5805683e37 : q11EdgeS003G028082P01AtanP2 = N3.frac (27521743563329870851992747077555726863921) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G028082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P01AtanP2_exact : (q11EdgeS003G028082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G028082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G028082P01AtanP2 = N3.frac (27521743563329870851992747077555726863921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b2906f5805683e37
  have hBridge2 : q11EdgeS003G028082P01AtanP1 = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_eb5a9a89e003083b
  have hBridge3 : q11EdgeS003G028082P01AtanDown = N3.frac (-12880092619) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12880092619 : Int) * (-12880092619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165896785874018279161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P01AtanDown ^ 2) = (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) := pow_two q11EdgeS003G028082P01AtanDown
  have hBridge10 : (q11EdgeS003G028082P01AtanDown ^ 2) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (165896785874018279161 : Int) * (165896785874018279161 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (27521743563329870851992747077555726863921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P01AtanP1 * (q11EdgeS003G028082P01AtanDown ^ 2)) = N3.frac (27521743563329870851992747077555726863921) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27521743563329870851992747077555726863921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (27521743563329870851992747077555726863921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P01AtanP1 * (q11EdgeS003G028082P01AtanDown ^ 2)) = q11EdgeS003G028082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P01AtanDown ^ 2) 1 q11EdgeS003G028082P01AtanP1 q11EdgeS003G028082P01AtanP2 q11EdgeS003G028082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_47f40ed4a6287cd2 : q11EdgeS003G028082P01AtanP3 = N3.frac (4565768798805376417542709528531714473440994593669771637050281) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G028082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P01AtanP3_exact : (q11EdgeS003G028082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G028082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G028082P01AtanP3 = N3.frac (4565768798805376417542709528531714473440994593669771637050281) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_47f40ed4a6287cd2
  have hBridge2 : q11EdgeS003G028082P01AtanP2 = N3.frac (27521743563329870851992747077555726863921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b2906f5805683e37
  have hBridge3 : q11EdgeS003G028082P01AtanDown = N3.frac (-12880092619) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12880092619 : Int) * (-12880092619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165896785874018279161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P01AtanDown ^ 2) = (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) := pow_two q11EdgeS003G028082P01AtanDown
  have hBridge10 : (q11EdgeS003G028082P01AtanDown ^ 2) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27521743563329870851992747077555726863921 : Int) * (165896785874018279161 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (4565768798805376417542709528531714473440994593669771637050281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P01AtanP2 * (q11EdgeS003G028082P01AtanDown ^ 2)) = N3.frac (4565768798805376417542709528531714473440994593669771637050281) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4565768798805376417542709528531714473440994593669771637050281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (4565768798805376417542709528531714473440994593669771637050281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P01AtanP2 * (q11EdgeS003G028082P01AtanDown ^ 2)) = q11EdgeS003G028082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P01AtanDown ^ 2) 2 q11EdgeS003G028082P01AtanP2 q11EdgeS003G028082P01AtanP3 q11EdgeS003G028082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4f627f884f43ffb4 : q11EdgeS003G028082P01AtanP4 = N3.frac (757446368765689176964014239987807196030395605382091799302386731365117469651494241) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G028082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P01AtanP4_exact : (q11EdgeS003G028082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G028082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G028082P01AtanP4 = N3.frac (757446368765689176964014239987807196030395605382091799302386731365117469651494241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4f627f884f43ffb4
  have hBridge2 : q11EdgeS003G028082P01AtanP3 = N3.frac (4565768798805376417542709528531714473440994593669771637050281) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_47f40ed4a6287cd2
  have hBridge3 : q11EdgeS003G028082P01AtanDown = N3.frac (-12880092619) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12880092619 : Int) * (-12880092619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165896785874018279161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P01AtanDown ^ 2) = (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) := pow_two q11EdgeS003G028082P01AtanDown
  have hBridge10 : (q11EdgeS003G028082P01AtanDown ^ 2) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4565768798805376417542709528531714473440994593669771637050281 : Int) * (165896785874018279161 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (757446368765689176964014239987807196030395605382091799302386731365117469651494241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P01AtanP3 * (q11EdgeS003G028082P01AtanDown ^ 2)) = N3.frac (757446368765689176964014239987807196030395605382091799302386731365117469651494241) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (757446368765689176964014239987807196030395605382091799302386731365117469651494241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (757446368765689176964014239987807196030395605382091799302386731365117469651494241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P01AtanP3 * (q11EdgeS003G028082P01AtanDown ^ 2)) = q11EdgeS003G028082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P01AtanDown ^ 2) 3 q11EdgeS003G028082P01AtanP3 q11EdgeS003G028082P01AtanP4 q11EdgeS003G028082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c051286aba964bd4 : q11EdgeS003G028082P01AtanP5 = N3.frac (125657918050174224552961897178485781478149912307356683345243905872933880590377520235332823911121811801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G028082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P01AtanP5_exact : (q11EdgeS003G028082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G028082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G028082P01AtanP5 = N3.frac (125657918050174224552961897178485781478149912307356683345243905872933880590377520235332823911121811801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c051286aba964bd4
  have hBridge2 : q11EdgeS003G028082P01AtanP4 = N3.frac (757446368765689176964014239987807196030395605382091799302386731365117469651494241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4f627f884f43ffb4
  have hBridge3 : q11EdgeS003G028082P01AtanDown = N3.frac (-12880092619) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12880092619 : Int) * (-12880092619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165896785874018279161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P01AtanDown ^ 2) = (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) := pow_two q11EdgeS003G028082P01AtanDown
  have hBridge10 : (q11EdgeS003G028082P01AtanDown ^ 2) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (757446368765689176964014239987807196030395605382091799302386731365117469651494241 : Int) * (165896785874018279161 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (125657918050174224552961897178485781478149912307356683345243905872933880590377520235332823911121811801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P01AtanP4 * (q11EdgeS003G028082P01AtanDown ^ 2)) = N3.frac (125657918050174224552961897178485781478149912307356683345243905872933880590377520235332823911121811801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125657918050174224552961897178485781478149912307356683345243905872933880590377520235332823911121811801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (125657918050174224552961897178485781478149912307356683345243905872933880590377520235332823911121811801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P01AtanP4 * (q11EdgeS003G028082P01AtanDown ^ 2)) = q11EdgeS003G028082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P01AtanDown ^ 2) 4 q11EdgeS003G028082P01AtanP4 q11EdgeS003G028082P01AtanP5 q11EdgeS003G028082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a1ce51075973fe4b : q11EdgeS003G028082P01AtanP6 = N3.frac (20846244724144689840371677169428714192979582199061278892097952323204816772401464383249777863250284826058279344362522178961) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G028082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P01AtanP6_exact : (q11EdgeS003G028082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G028082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G028082P01AtanP6 = N3.frac (20846244724144689840371677169428714192979582199061278892097952323204816772401464383249777863250284826058279344362522178961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a1ce51075973fe4b
  have hBridge2 : q11EdgeS003G028082P01AtanP5 = N3.frac (125657918050174224552961897178485781478149912307356683345243905872933880590377520235332823911121811801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c051286aba964bd4
  have hBridge3 : q11EdgeS003G028082P01AtanDown = N3.frac (-12880092619) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12880092619 : Int) * (-12880092619 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165896785874018279161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P01AtanDown ^ 2) = (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanDown) := pow_two q11EdgeS003G028082P01AtanDown
  have hBridge10 : (q11EdgeS003G028082P01AtanDown ^ 2) = N3.frac (165896785874018279161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (125657918050174224552961897178485781478149912307356683345243905872933880590377520235332823911121811801 : Int) * (165896785874018279161 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (20846244724144689840371677169428714192979582199061278892097952323204816772401464383249777863250284826058279344362522178961 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P01AtanP5 * (q11EdgeS003G028082P01AtanDown ^ 2)) = N3.frac (20846244724144689840371677169428714192979582199061278892097952323204816772401464383249777863250284826058279344362522178961) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20846244724144689840371677169428714192979582199061278892097952323204816772401464383249777863250284826058279344362522178961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (20846244724144689840371677169428714192979582199061278892097952323204816772401464383249777863250284826058279344362522178961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P01AtanP5 * (q11EdgeS003G028082P01AtanDown ^ 2)) = q11EdgeS003G028082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P01AtanDown ^ 2) 5 q11EdgeS003G028082P01AtanP5 q11EdgeS003G028082P01AtanP6 q11EdgeS003G028082P01AtanP5_exact hBridge19
def q11EdgeS003G028082P01AtanSeries : QI := ⟨((-107876302554767268486409402772356664862445536888513102235128871723954458023487179118381974044271119399770507838376411712014358220944142189149537761270611 : Rat) / (45045 * 2 ^ 494)), ((-107876302552671877804196253338836515085123762003111189352288588216487694339470759045614479296365864892604935077904277035042753037057417397012980942988461 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G028082P01AtanShifted : QI := ⟨((43538199515074334395895975407489977052549999868044892700180434826026898465982983167519799086294631204553365261108044453734585059103653126402140128180241286292720902941 : Rat) / (4295825958251953125 * 2 ^ 494)), ((43538199515274166423981775404954772473342820697872858246020959598441303488040278913144252448497325351049468159359842196643638195723283989910662667039305291697691499747 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G028082P01AtanPositive : QI := ⟨((301593152707593097876200218852396960629000154649346945055787015077938513553486480541591949727416237296750334054515408238384277273978782422763284130489780346579316433693 : Rat) / (4295825958251953125 * 2 ^ 494)), ((301593152707792929905384606064306942534656913348050169791021646126418103149687922578203316136299684117920805612239823136300317942726255171649349279227543889575082663139 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G028082P01AtanValue : QI := ⟨((1509234651101 : Rat) / 1099511627776), ((1509234651103 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_11ba3af182a2c60b : q11EdgeS003G028082P01AtanSeries.lo = N3.frac (-107876302554767268486409402772356664862445536888513102235128871723954458023487179118381974044271119399770507838376411712014358220944142189149537761270611) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G028082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7814287ffa7b20b9 : q11EdgeS003G028082P01AtanSeries.hi = N3.frac (-107876302552671877804196253338836515085123762003111189352288588216487694339470759045614479296365864892604935077904277035042753037057417397012980942988461) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G028082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P01AtanSeries_exact : atser q11EdgeS003G028082P01AtanRatio = q11EdgeS003G028082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G028082P01AtanRatio q11EdgeS003G028082P01AtanDown q11EdgeS003G028082P01AtanUp q11EdgeS003G028082P01AtanH0 q11EdgeS003G028082P01AtanP6 q11EdgeS003G028082P01AtanSeries
    q11EdgeS003G028082P01AtanDown_exact q11EdgeS003G028082P01AtanUp_exact q11EdgeS003G028082P01AtanH0_exact q11EdgeS003G028082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P01AtanDown = N3.frac (-12880092619) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G028082P01AtanUp = N3.frac (-51520370475) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G028082P01AtanH0 = N3.frac (8526760092065346104389264375354210135822500977471613178577354070550995236229973462292466470184454117109216021468688253) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0f24b145a06541e9
  have hBridge7 : q11EdgeS003G028082P01AtanP6 = N3.frac (20846244724144689840371677169428714192979582199061278892097952323204816772401464383249777863250284826058279344362522178961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a1ce51075973fe4b
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-12880092619 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12880092618 rfl
  have hBridge11 : q11EdgeS003G028082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-12880092619 : Int) * (8526760092065346104389264375354210135822500977471613178577354070550995236229973462292466470184454117109216021468688253 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-109825459725794624824824567583839407480982382334052410183417307084653479005269842578239072201927771042322574894995397107077304607 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanH0) = N3.frac (-109825459725794624824824567583839407480982382334052410183417307084653479005269842578239072201927771042322574894995397107077304607) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G028082P01AtanDown) = N3.frac (12880092619) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-12880092619) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (12880092619 : Int) * (20846244724144689840371677169428714192979582199061278892097952323204816772401464383249777863250284826058279344362522178961 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (268501562805323710701015527326609594123656858299832966986811333143124262935455504307486851089839584937760942647163881177459373188859 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G028082P01AtanDown) * q11EdgeS003G028082P01AtanP6) = N3.frac (268501562805323710701015527326609594123656858299832966986811333143124262935455504307486851089839584937760942647163881177459373188859) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (268501562805323710701015527326609594123656858299832966986811333143124262935455504307486851089839584937760942647163881177459373188859 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (268501562805323710701015527326609594123656858299832966986811333143124262935455504307486851089839584937760942647163881177459373188859 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G028082P01AtanDown) * q11EdgeS003G028082P01AtanP6) / (13 : Rat)) = N3.frac (268501562805323710701015527326609594123656858299832966986811333143124262935455504307486851089839584937760942647163881177459373188859) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-109825459725794624824824567583839407480982382334052410183417307084653479005269842578239072201927771042322574894995397107077304607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (268501562805323710701015527326609594123656858299832966986811333143124262935455504307486851089839584937760942647163881177459373188859 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-107876302554767268486409402772356664862445536888513102235128871723954458023487179118381974044271119399770507838376411712014358220944142189149537761270611 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanH0) - (((-q11EdgeS003G028082P01AtanDown) * q11EdgeS003G028082P01AtanP6) / (13 : Rat))) = N3.frac (-107876302554767268486409402772356664862445536888513102235128871723954458023487179118381974044271119399770507838376411712014358220944142189149537761270611) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-109825459725794624824824567583839407480982382334052410183417307084653479005269842578239072201927771042322574894995397107077304607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (268501562805323710701015527326609594123656858299832966986811333143124262935455504307486851089839584937760942647163881177459373188859 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-107876302554767266625693572531463349704407932515108614958186843706111996804884640436530831901564474548886629785788088093331025676098445629356081562477741 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanH0) + (((-q11EdgeS003G028082P01AtanDown) * q11EdgeS003G028082P01AtanP6) / (13 : Rat))) = N3.frac (-107876302554767266625693572531463349704407932515108614958186843706111996804884640436530831901564474548886629785788088093331025676098445629356081562477741) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-51520370475 : Int) * 274877906944 - (-12880092619 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G028082P01AtanUp - q11EdgeS003G028082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-107876302554767266625693572531463349704407932515108614958186843706111996804884640436530831901564474548886629785788088093331025676098445629356081562477741 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-107876302552671877804196253338836515085123762003111189352288588216487694339470759045614479296365864892604935077904277035042753037057417397012980942988461 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanH0) + (((-q11EdgeS003G028082P01AtanDown) * q11EdgeS003G028082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G028082P01AtanUp - q11EdgeS003G028082P01AtanDown)) = N3.frac (-107876302552671877804196253338836515085123762003111189352288588216487694339470759045614479296365864892604935077904277035042753037057417397012980942988461) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G028082P01AtanSeries.lo = N3.frac (-107876302554767268486409402772356664862445536888513102235128871723954458023487179118381974044271119399770507838376411712014358220944142189149537761270611) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_11ba3af182a2c60b
  have hBridge53 : q11EdgeS003G028082P01AtanSeries.hi = N3.frac (-107876302552671877804196253338836515085123762003111189352288588216487694339470759045614479296365864892604935077904277035042753037057417397012980942988461) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7814287ffa7b20b9
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-107876302554767268486409402772356664862445536888513102235128871723954458023487179118381974044271119399770507838376411712014358220944142189149537761270611 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-107876302554767268486409402772356664862445536888513102235128871723954458023487179118381974044271119399770507838376411712014358220944142189149537761270611 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanH0) - (((-q11EdgeS003G028082P01AtanDown) * q11EdgeS003G028082P01AtanP6) / (13 : Rat))) = q11EdgeS003G028082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-107876302552671877804196253338836515085123762003111189352288588216487694339470759045614479296365864892604935077904277035042753037057417397012980942988461 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-107876302552671877804196253338836515085123762003111189352288588216487694339470759045614479296365864892604935077904277035042753037057417397012980942988461 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G028082P01AtanDown * q11EdgeS003G028082P01AtanH0) + (((-q11EdgeS003G028082P01AtanDown) * q11EdgeS003G028082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G028082P01AtanUp - q11EdgeS003G028082P01AtanDown)) = q11EdgeS003G028082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_dcae7a9e65232b73 : q11EdgeS003G028082P01AtanShifted.lo = N3.frac (43538199515074334395895975407489977052549999868044892700180434826026898465982983167519799086294631204553365261108044453734585059103653126402140128180241286292720902941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G028082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_92699be07e26b0d8 : q11EdgeS003G028082P01AtanShifted.hi = N3.frac (43538199515274166423981775404954772473342820697872858246020959598441303488040278913144252448497325351049468159359842196643638195723283989910662667039305291697691499747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G028082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P01AtanShifted_exact : atanS q11EdgeS003G028082P01AtanReduced = q11EdgeS003G028082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G028082P01AtanReduced q11EdgeS003G028082P01AtanRatio q11EdgeS003G028082P01AtanIndex q11EdgeS003G028082P01AtanSeries q11EdgeS003G028082P01AtanShifted
    q11EdgeS003G028082P01AtanIndex_exact q11EdgeS003G028082P01AtanRatio_exact q11EdgeS003G028082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G028082P01AtanSeries.lo = N3.frac (-107876302554767268486409402772356664862445536888513102235128871723954458023487179118381974044271119399770507838376411712014358220944142189149537761270611) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_11ba3af182a2c60b
  have hBridge9 : q11EdgeS003G028082P01AtanSeries.hi = N3.frac (-107876302552671877804196253338836515085123762003111189352288588216487694339470759045614479296365864892604935077904277035042753037057417397012980942988461) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7814287ffa7b20b9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-107876302554767268486409402772356664862445536888513102235128871723954458023487179118381974044271119399770507838376411712014358220944142189149537761270611 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (43538199515074334395895975407489977052549999868044892700180434826026898465982983167519799086294631204553365261108044453734585059103653126402140128180241286292720902941 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G028082P01AtanSeries.lo) = N3.frac (43538199515074334395895975407489977052549999868044892700180434826026898465982983167519799086294631204553365261108044453734585059103653126402140128180241286292720902941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-107876302552671877804196253338836515085123762003111189352288588216487694339470759045614479296365864892604935077904277035042753037057417397012980942988461 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (43538199515274166423981775404954772473342820697872858246020959598441303488040278913144252448497325351049468159359842196643638195723283989910662667039305291697691499747 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G028082P01AtanSeries.hi) = N3.frac (43538199515274166423981775404954772473342820697872858246020959598441303488040278913144252448497325351049468159359842196643638195723283989910662667039305291697691499747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G028082P01AtanShifted.lo = N3.frac (43538199515074334395895975407489977052549999868044892700180434826026898465982983167519799086294631204553365261108044453734585059103653126402140128180241286292720902941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dcae7a9e65232b73
  have hBridge21 : q11EdgeS003G028082P01AtanShifted.hi = N3.frac (43538199515274166423981775404954772473342820697872858246020959598441303488040278913144252448497325351049468159359842196643638195723283989910662667039305291697691499747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_92699be07e26b0d8
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (43538199515074334395895975407489977052549999868044892700180434826026898465982983167519799086294631204553365261108044453734585059103653126402140128180241286292720902941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (43538199515074334395895975407489977052549999868044892700180434826026898465982983167519799086294631204553365261108044453734585059103653126402140128180241286292720902941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G028082P01AtanSeries.lo) = q11EdgeS003G028082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (43538199515274166423981775404954772473342820697872858246020959598441303488040278913144252448497325351049468159359842196643638195723283989910662667039305291697691499747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (43538199515274166423981775404954772473342820697872858246020959598441303488040278913144252448497325351049468159359842196643638195723283989910662667039305291697691499747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G028082P01AtanSeries.hi) = q11EdgeS003G028082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G028082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3816f303f32bcac4 : q11EdgeS003G028082P01AtanPositive.lo = N3.frac (301593152707593097876200218852396960629000154649346945055787015077938513553486480541591949727416237296750334054515408238384277273978782422763284130489780346579316433693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G028082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af6f48abb9cac12f : q11EdgeS003G028082P01AtanPositive.hi = N3.frac (301593152707792929905384606064306942534656913348050169791021646126418103149687922578203316136299684117920805612239823136300317942726255171649349279227543889575082663139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G028082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P01AtanPositive_exact : atanP q11EdgeS003G028082P01AtanMagnitude = q11EdgeS003G028082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G028082P01AtanMagnitude q11EdgeS003G028082P01AtanReduced q11EdgeS003G028082P01AtanShifted q11EdgeS003G028082P01AtanPositive
    q11EdgeS003G028082P01AtanReduced_exact q11EdgeS003G028082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P01AtanMagnitude = N3.frac (201500573123509262783) (40459373065000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40459373065000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40459373064999999999 rfl
  have hInt7 : (1 : Int) * 40459373065000000000 < (201500573123509262783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161041200058509262782 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G028082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G028082P01AtanShifted.lo = N3.frac (43538199515074334395895975407489977052549999868044892700180434826026898465982983167519799086294631204553365261108044453734585059103653126402140128180241286292720902941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dcae7a9e65232b73
  have hBridge24 : q11EdgeS003G028082P01AtanShifted.hi = N3.frac (43538199515274166423981775404954772473342820697872858246020959598441303488040278913144252448497325351049468159359842196643638195723283989910662667039305291697691499747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_92699be07e26b0d8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (43538199515274166423981775404954772473342820697872858246020959598441303488040278913144252448497325351049468159359842196643638195723283989910662667039305291697691499747 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (301593152707593097876200218852396960629000154649346945055787015077938513553486480541591949727416237296750334054515408238384277273978782422763284130489780346579316433693 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082P01AtanShifted.hi) = N3.frac (301593152707593097876200218852396960629000154649346945055787015077938513553486480541591949727416237296750334054515408238384277273978782422763284130489780346579316433693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (43538199515074334395895975407489977052549999868044892700180434826026898465982983167519799086294631204553365261108044453734585059103653126402140128180241286292720902941 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (301593152707792929905384606064306942534656913348050169791021646126418103149687922578203316136299684117920805612239823136300317942726255171649349279227543889575082663139 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082P01AtanShifted.lo) = N3.frac (301593152707792929905384606064306942534656913348050169791021646126418103149687922578203316136299684117920805612239823136300317942726255171649349279227543889575082663139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G028082P01AtanPositive.lo = N3.frac (301593152707593097876200218852396960629000154649346945055787015077938513553486480541591949727416237296750334054515408238384277273978782422763284130489780346579316433693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3816f303f32bcac4
  have hBridge46 : q11EdgeS003G028082P01AtanPositive.hi = N3.frac (301593152707792929905384606064306942534656913348050169791021646126418103149687922578203316136299684117920805612239823136300317942726255171649349279227543889575082663139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_af6f48abb9cac12f
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (301593152707593097876200218852396960629000154649346945055787015077938513553486480541591949727416237296750334054515408238384277273978782422763284130489780346579316433693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (301593152707593097876200218852396960629000154649346945055787015077938513553486480541591949727416237296750334054515408238384277273978782422763284130489780346579316433693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082P01AtanShifted.hi) = q11EdgeS003G028082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (301593152707792929905384606064306942534656913348050169791021646126418103149687922578203316136299684117920805612239823136300317942726255171649349279227543889575082663139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (301593152707792929905384606064306942534656913348050169791021646126418103149687922578203316136299684117920805612239823136300317942726255171649349279227543889575082663139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082P01AtanShifted.lo) = q11EdgeS003G028082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G028082P01AtanValue_exact : atanI q11EdgeS003G028082P01AtanArgument = q11EdgeS003G028082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G028082P01AtanArgument q11EdgeS003G028082P01AtanMagnitude q11EdgeS003G028082P01AtanPositive q11EdgeS003G028082P01AtanValue
    q11EdgeS003G028082P01AtanMagnitude_exact q11EdgeS003G028082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P01AtanArgument = N3.frac (201500573123509262783) (40459373065000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40459373065000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40459373064999999999 rfl
  have hInt7 : (0 : Int) * 40459373065000000000 ≤ (201500573123509262783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201500573123509262783 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G028082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082P01AtanPositive.lo = N3.frac (301593152707593097876200218852396960629000154649346945055787015077938513553486480541591949727416237296750334054515408238384277273978782422763284130489780346579316433693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3816f303f32bcac4
  have hBridge10 : q11EdgeS003G028082P01AtanPositive.hi = N3.frac (301593152707792929905384606064306942534656913348050169791021646126418103149687922578203316136299684117920805612239823136300317942726255171649349279227543889575082663139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_af6f48abb9cac12f
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1509234651101 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (301593152707593097876200218852396960629000154649346945055787015077938513553486480541591949727416237296750334054515408238384277273978782422763284130489780346579316433693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 181330446422213762307766861275331841268548475339637445281043950785620441446446201848100444779429097747907233885146453509724480248099382957413673672117645503177601056768 rfl
  have hInt13 : (301593152707593097876200218852396960629000154649346945055787015077938513553486480541591949727416237296750334054515408238384277273978782422763284130489780346579316433693 : Int) * 1099511627776 < ((1509234651101 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 38386996466823534665020712499719996610272779873399469547785307411762167889704333086773287115094333253490272540421923565784041727640524560745452855882354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS003G028082P01AtanPositive.lo) = N3.frac (1509234651101) 1099511627776 := root129_rdn_cert (1509234651101 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1509234651103 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (301593152707792929905384606064306942534656913348050169791021646126418103149687922578203316136299684117920805612239823136300317942726255171649349279227543889575082663139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 181330643223483186347201746571649222536957389104776335852797819420119912183371734248232913891583626765591498284428822309765331486278257891496492065181535917718963748863 rfl
  have hInt17 : (301593152707792929905384606064306942534656913348050169791021646126418103149687922578203316136299684117920805612239823136300317942726255171649349279227543889575082663139 : Int) * 1099511627776 ≤ (1509234651103 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 38386799665554110625585827203402615341863866108260578976031438777262697152778800686640818002939804235806008141139554765743190489461649626662634462818464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS003G028082P01AtanPositive.hi) = N3.frac (1509234651103) 1099511627776 := root129_rup_cert (1509234651103 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G028082P01AtanValue.lo = N3.frac (1509234651101) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G028082P01AtanValue.hi = N3.frac (1509234651103) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1509234651101 : Int) * 1099511627776 = (1509234651101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G028082P01AtanPositive.lo) = q11EdgeS003G028082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1509234651103 : Int) * 1099511627776 = (1509234651103 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G028082P01AtanPositive.hi) = q11EdgeS003G028082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G028082P01 : EV := ⟨⟨((-74637980435 : Rat) / 1099511627776), ((-74637980431 : Rat) / 1099511627776)⟩, ⟨((1516549063369 : Rat) / 2199023255552), ((1516549063371 : Rat) / 2199023255552)⟩, ⟨((1509234651101 : Rat) / 1099511627776), ((1509234651103 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G028082P01AtU_exact : edge q11EdgeS003G028082P01U q11EdgeS003G028082Y = q11EdgeS003G028082P01 := by
  refine q11Edge082_exact q11EdgeS003G028082P01U q11EdgeS003G028082Y q11EdgeS003G028082P01LogArgument q11EdgeS003G028082P01AtanArgument q11EdgeS003G028082P01LogValue q11EdgeS003G028082P01AtanValue q11EdgeS003G028082P01
    q11EdgeS003G028082P01LogArgument_exact q11EdgeS003G028082P01AtanArgument_exact q11EdgeS003G028082P01LogValue_exact q11EdgeS003G028082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P01U = N3.frac (201500573123509262783) (103121528706189522500) := rfl
  have hBridge5 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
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
  have hInt17 : 0 < (103121528706189522500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103121528706189522499 rfl
  have hInt18 : (0 : Int) * 103121528706189522500 ≤ (201500573123509262783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201500573123509262783 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G028082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (41248611482475809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41248611482475808 rfl
  have hInt22 : (0 : Int) * 41248611482475809 ≤ (16183749226000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16183749226000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G028082P01LogValue.lo = N3.frac (1516549063369) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G028082P01LogValue.hi = N3.frac (1516549063371) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1516549063369 : Int) * (2199023255552 : Int) = (1516549063369 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P01LogValue.lo) = N3.frac (1516549063369) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1516549063371 : Int) * (2199023255552 : Int) = (1516549063371 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P01LogValue.hi) = N3.frac (1516549063371) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G028082P01AtanValue.lo = N3.frac (1509234651101) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G028082P01AtanValue.hi = N3.frac (1509234651103) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1516549063369 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-682474192183 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P01LogValue.lo) - (1 : Rat)) = N3.frac (-682474192183) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (103121528706189522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (226766639772983906260662353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (201500573123509262783 : Int) * (-682474192183 : Int) * (226766639772983906260662353920000 : Int) = (-137518940866878505203945791425289 : Int) * 103121528706189522500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P01LogValue.lo) - (1 : Rat))) = N3.frac (-137518940866878505203945791425289) (226766639772983906260662353920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16183749226000000 : Int) * (1509234651101 : Int) * (354322874645287353532284928 : Int) = (190820899348501474983015625 : Int) * 41248611482475809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G028082Y * q11EdgeS003G028082P01AtanValue.lo) = N3.frac (190820899348501474983015625) (354322874645287353532284928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (226766639772983906260662353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (226766639772983906260662353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-137518940866878505203945791425289 : Int) * 354322874645287353532284928 + (190820899348501474983015625 : Int) * 226766639772983906260662353920000) * (226766639772983906260662353920000 : Int) = (-15393565283837561214815791425289 : Int) * 226766639772983906260662353920000 * 354322874645287353532284928 := rfl
  have hBridge57 : ((q11EdgeS003G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P01AtanValue.lo)) = N3.frac (-15393565283837561214815791425289) (226766639772983906260662353920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1516549063371 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-682474192181 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P01LogValue.hi) - (1 : Rat)) = N3.frac (-682474192181) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (103121528706189522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (226766639772983906260662353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (201500573123509262783 : Int) * (-682474192181 : Int) * (226766639772983906260662353920000 : Int) = (-137518940866475504057698772899723 : Int) * 103121528706189522500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P01LogValue.hi) - (1 : Rat))) = N3.frac (-137518940866475504057698772899723) (226766639772983906260662353920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16183749226000000 : Int) * (1509234651103 : Int) * (354322874645287353532284928 : Int) = (190820899348754346064671875 : Int) * 41248611482475809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G028082Y * q11EdgeS003G028082P01AtanValue.hi) = N3.frac (190820899348754346064671875) (354322874645287353532284928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (226766639772983906260662353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (226766639772983906260662353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-137518940866475504057698772899723 : Int) * 354322874645287353532284928 + (190820899348754346064671875 : Int) * 226766639772983906260662353920000) * (226766639772983906260662353920000 : Int) = (-15393565283272722576308772899723 : Int) * 226766639772983906260662353920000 * 354322874645287353532284928 := rfl
  have hBridge77 : ((q11EdgeS003G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P01AtanValue.hi)) = N3.frac (-15393565283272722576308772899723) (226766639772983906260662353920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (226766639772983906260662353920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-74637980435 : Int) * 226766639772983906260662353920000 ≤ (-15393565283837561214815791425289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178305241781035944012794073972736 rfl
  have hInt80 : (-15393565283837561214815791425289 : Int) * 1099511627776 < ((-74637980435 : Int)+1) * 226766639772983906260662353920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48461397991947962247868279947263 rfl
  have hBridge81 : (rdn ((q11EdgeS003G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P01AtanValue.lo))) = N3.frac (-74637980435) 1099511627776 := root129_rdn_cert (-74637980435 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (226766639772983906260662353920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-74637980431 : Int)-1) * 226766639772983906260662353920000 < (-15393565283272722576308772899723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119051973317715798676467143933951 rfl
  have hInt84 : (-15393565283272722576308772899723 : Int) * 1099511627776 ≤ (-74637980431 : Int) * 226766639772983906260662353920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107714666455268107584195209986048 rfl
  have hBridge85 : (rup ((q11EdgeS003G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P01AtanValue.hi))) = N3.frac (-74637980431) 1099511627776 := root129_rup_cert (-74637980431 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G028082P01.g.lo = N3.frac (-74637980435) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-74637980435 : Int) * 1099511627776 = (-74637980435 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P01AtanValue.lo))) = q11EdgeS003G028082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G028082P01.g.hi = N3.frac (-74637980431) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-74637980431 : Int) * 1099511627776 = (-74637980431 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P01AtanValue.hi))) = q11EdgeS003G028082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G028082P01.l.lo = N3.frac (1516549063369) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1516549063369 : Int) * 2199023255552 = (1516549063369 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P01LogValue.lo) = q11EdgeS003G028082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G028082P01.l.hi = N3.frac (1516549063371) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1516549063371 : Int) * 2199023255552 = (1516549063371 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P01LogValue.hi) = q11EdgeS003G028082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G028082P01.a.lo = N3.frac (1509234651101) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1509234651101 : Int) * 1099511627776 = (1509234651101 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G028082P01AtanValue.lo = q11EdgeS003G028082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G028082P01.a.hi = N3.frac (1509234651103) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1509234651103 : Int) * 1099511627776 = (1509234651103 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G028082P01AtanValue.hi = q11EdgeS003G028082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G028082P01_exact : edge (q11EdgeS003G028082X - pinnedEdge 1) q11EdgeS003G028082Y = q11EdgeS003G028082P01 := by
  rw [q11EdgeS003G028082P01U_exact]
  exact q11EdgeS003G028082P01AtU_exact

end Li2Lean.P0.Q11Data
end
