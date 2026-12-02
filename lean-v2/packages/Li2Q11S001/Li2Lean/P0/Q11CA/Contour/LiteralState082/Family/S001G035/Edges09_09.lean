/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G035.Coordinates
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
def q11EdgeS001G035082F00U : Rat := ((14537878076060809748829 : Rat) / 5016804105376814605000)
def q11EdgeS001G035082F00LogArgument : Rat := ((211790510999442318555022569371560646066871241 : Rat) / 25168323431725661139517896296541306025000000)
def q11EdgeS001G035082F00AtanArgument : Rat := ((14537878076060809748829 : Rat) / 663786144050000000000)
theorem q11EdgeS001G035082F00U_exact : q11EdgeS001G035082X + frequencyEdge 0 = q11EdgeS001G035082F00U := by
  have hBridge1 : q11EdgeS001G035082X = N3.frac (12029476023372402446329) (5016804105376814605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029476023372402446329 : Int) * 2 + (1 : Int) * 5016804105376814605000) * (5016804105376814605000 : Int) = (14537878076060809748829 : Int) * 5016804105376814605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G035082X + frequencyEdge 0) = N3.frac (14537878076060809748829) (5016804105376814605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G035082F00U = N3.frac (14537878076060809748829) (5016804105376814605000) := rfl
  have hInt9 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14537878076060809748829 : Int) * 5016804105376814605000 = (14537878076060809748829 : Int) * 5016804105376814605000 := rfl
  have hBridge12 : (q11EdgeS001G035082X + frequencyEdge 0) = q11EdgeS001G035082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G035082F00LogArgument_exact : q11EdgeS001G035082F00U ^ 2 + q11EdgeS001G035082Y ^ 2 = q11EdgeS001G035082F00LogArgument := by
  have hBridge1 : q11EdgeS001G035082F00U = N3.frac (14537878076060809748829) (5016804105376814605000) := rfl
  have hInt2 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14537878076060809748829 : Int) * (14537878076060809748829 : Int) * (25168323431725661139517896296541306025000000 : Int) = (211349898954409551204620069371560646066871241 : Int) * 5016804105376814605000 * 5016804105376814605000 := rfl
  have hBridge6 : (q11EdgeS001G035082F00U * q11EdgeS001G035082F00U) = N3.frac (211349898954409551204620069371560646066871241) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F00U ^ 2) = (q11EdgeS001G035082F00U * q11EdgeS001G035082F00U) := pow_two q11EdgeS001G035082F00U
  have hBridge8 : (q11EdgeS001G035082F00U ^ 2) = N3.frac (211349898954409551204620069371560646066871241) (25168323431725661139517896296541306025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
  have hInt10 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006732937269026445580715851861652241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132757228810000000 : Int) * (132757228810000000 : Int) * (1006732937269026445580715851861652241 : Int) = (17624481801310694016100000000000000 : Int) * 1003360821075362921 * 1003360821075362921 := rfl
  have hBridge14 : (q11EdgeS001G035082Y * q11EdgeS001G035082Y) = N3.frac (17624481801310694016100000000000000) (1006732937269026445580715851861652241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G035082Y ^ 2) = (q11EdgeS001G035082Y * q11EdgeS001G035082Y) := pow_two q11EdgeS001G035082Y
  have hBridge16 : (q11EdgeS001G035082Y ^ 2) = N3.frac (17624481801310694016100000000000000) (1006732937269026445580715851861652241) := hBridge15.trans hBridge14
  have hInt17 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006732937269026445580715851861652241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211349898954409551204620069371560646066871241 : Int) * 1006732937269026445580715851861652241 + (17624481801310694016100000000000000 : Int) * 25168323431725661139517896296541306025000000) * (25168323431725661139517896296541306025000000 : Int) = (211790510999442318555022569371560646066871241 : Int) * 25168323431725661139517896296541306025000000 * 1006732937269026445580715851861652241 := rfl
  have hBridge21 : ((q11EdgeS001G035082F00U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = N3.frac (211790510999442318555022569371560646066871241) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G035082F00LogArgument = N3.frac (211790510999442318555022569371560646066871241) (25168323431725661139517896296541306025000000) := rfl
  have hInt23 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211790510999442318555022569371560646066871241 : Int) * 25168323431725661139517896296541306025000000 = (211790510999442318555022569371560646066871241 : Int) * 25168323431725661139517896296541306025000000 := rfl
  have hBridge26 : ((q11EdgeS001G035082F00U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = q11EdgeS001G035082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G035082F00AtanArgument_exact : q11EdgeS001G035082F00U / q11EdgeS001G035082Y = q11EdgeS001G035082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G035082F00U = N3.frac (14537878076060809748829) (5016804105376814605000) := rfl
  have hBridge2 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (132757228810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14537878076060809748829 : Int) * 1003360821075362921 * (663786144050000000000 : Int) = (14537878076060809748829 : Int) * 5016804105376814605000 * (132757228810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G035082F00U / q11EdgeS001G035082Y) = N3.frac (14537878076060809748829) (663786144050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G035082F00AtanArgument = N3.frac (14537878076060809748829) (663786144050000000000) := rfl
  have hInt10 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14537878076060809748829 : Int) * 663786144050000000000 = (14537878076060809748829 : Int) * 663786144050000000000 := rfl
  have hBridge13 : (q11EdgeS001G035082F00U / q11EdgeS001G035082Y) = q11EdgeS001G035082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G035082F00LogK : Int := 3
def q11EdgeS001G035082F00LogDown : Rat := ((1156543711225 : Rat) / 1099511627776)
def q11EdgeS001G035082F00LogUp : Rat := ((578271855613 : Rat) / 549755813888)
def q11EdgeS001G035082F00LogY : Rat := ((57032083449 : Rat) / 2256055339001)
theorem q11EdgeS001G035082F00LogK_exact : logRed q11EdgeS001G035082F00LogArgument = q11EdgeS001G035082F00LogK := by
  have hBridge1 : q11EdgeS001G035082F00LogArgument = N3.frac (211790510999442318555022569371560646066871241) (25168323431725661139517896296541306025000000) := rfl
  have hInt2 : (25168323431725661139517896296541306025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5148275137407406713276635193506899612997639 : Int) * 211790510999442318555022569371560646066871241 + (43322544907492821156106662931715775807236874 : Int) * 25168323431725661139517896296541306025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G035082F00LogArgument.num = (211790510999442318555022569371560646066871241 : Int) ∧ q11EdgeS001G035082F00LogArgument.den = (25168323431725661139517896296541306025000000 : Nat) := N3.canonical hInt2 (-5148275137407406713276635193506899612997639) (43322544907492821156106662931715775807236874) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211790510999442318555022569371560646066871241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211790510999442318555022569371560646066871241 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211790510999442318555022569371560646066871241 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25168323431725661139517896296541306025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25168323431725661139517896296541306025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25168323431725661139517896296541306025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (201346587453805289116143170372330448200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211790510999442318555022569371560646066871241 : Int) * 1 * (201346587453805289116143170372330448200000000 : Int) = (211790510999442318555022569371560646066871241 : Int) * 25168323431725661139517896296541306025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G035082F00LogArgument / pow2z (3 : Int)) = N3.frac (211790510999442318555022569371560646066871241) (201346587453805289116143170372330448200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (201346587453805289116143170372330448200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201346587453805289116143170372330448199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211790510999442318555022569371560646066871241 : Int) * 3 ≤ (4 : Int) * 201346587453805289116143170372330448200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170014816816894200799504973374639854599386277 rfl
  have hBridge42 : (q11EdgeS001G035082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (201346587453805289116143170372330448200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201346587453805289116143170372330448199999999 rfl
  have hInt45 : (2 : Int) * 201346587453805289116143170372330448200000000 ≤ (211790510999442318555022569371560646066871241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 232678358090716377432781367370021041800613723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G035082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G035082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G035082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211790510999442318555022569371560646066871241 : Int) - (Nat.log2 25168323431725661139517896296541306025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G035082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G035082F00LogDown_exact : rdn (q11EdgeS001G035082F00LogArgument / pow2z q11EdgeS001G035082F00LogK) = q11EdgeS001G035082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G035082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G035082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F00LogArgument = N3.frac (211790510999442318555022569371560646066871241) (25168323431725661139517896296541306025000000) := rfl
  have hInt10 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201346587453805289116143170372330448200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211790510999442318555022569371560646066871241 : Int) * 1 * (201346587453805289116143170372330448200000000 : Int) = (211790510999442318555022569371560646066871241 : Int) * 25168323431725661139517896296541306025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F00LogArgument / pow2z q11EdgeS001G035082F00LogK) = N3.frac (211790510999442318555022569371560646066871241) (201346587453805289116143170372330448200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201346587453805289116143170372330448200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1156543711225 : Int) * 201346587453805289116143170372330448200000000 ≤ (211790510999442318555022569371560646066871241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194663979734071149290005705192189294311190016 rfl
  have hInt18 : (211790510999442318555022569371560646066871241 : Int) * 1099511627776 < ((1156543711225 : Int)+1) * 201346587453805289116143170372330448200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6682607719734139826137465180141153888809983 rfl
  have hBridge19 : (rdn (q11EdgeS001G035082F00LogArgument / pow2z q11EdgeS001G035082F00LogK)) = N3.frac (1156543711225) 1099511627776 := root129_rdn_cert (1156543711225 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082F00LogDown = N3.frac (1156543711225) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1156543711225 : Int) * 1099511627776 = (1156543711225 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G035082F00LogArgument / pow2z q11EdgeS001G035082F00LogK)) = q11EdgeS001G035082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082F00LogUp_exact : rup (q11EdgeS001G035082F00LogArgument / pow2z q11EdgeS001G035082F00LogK) = q11EdgeS001G035082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G035082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G035082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F00LogArgument = N3.frac (211790510999442318555022569371560646066871241) (25168323431725661139517896296541306025000000) := rfl
  have hInt10 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201346587453805289116143170372330448200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211790510999442318555022569371560646066871241 : Int) * 1 * (201346587453805289116143170372330448200000000 : Int) = (211790510999442318555022569371560646066871241 : Int) * 25168323431725661139517896296541306025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F00LogArgument / pow2z q11EdgeS001G035082F00LogK) = N3.frac (211790510999442318555022569371560646066871241) (201346587453805289116143170372330448200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201346587453805289116143170372330448200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1156543711226 : Int)-1) * 201346587453805289116143170372330448200000000 < (211790510999442318555022569371560646066871241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194663979734071149290005705192189294311190015 rfl
  have hInt18 : (211790510999442318555022569371560646066871241 : Int) * 1099511627776 ≤ (1156543711226 : Int) * 201346587453805289116143170372330448200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6682607719734139826137465180141153888809984 rfl
  have hBridge19 : (rup (q11EdgeS001G035082F00LogArgument / pow2z q11EdgeS001G035082F00LogK)) = N3.frac (1156543711226) 1099511627776 := root129_rup_cert (1156543711226 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082F00LogUp = N3.frac (578271855613) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1156543711226 : Int) * 549755813888 = (578271855613 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G035082F00LogArgument / pow2z q11EdgeS001G035082F00LogK)) = q11EdgeS001G035082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082F00LogY_exact : logCoordinate q11EdgeS001G035082F00LogDown = q11EdgeS001G035082F00LogY := by
  have hBridge1 : q11EdgeS001G035082F00LogDown = N3.frac (1156543711225) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1156543711225 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (57032083449 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G035082F00LogDown - (1 : Rat)) = N3.frac (57032083449) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1156543711225 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2256055339001 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G035082F00LogDown + (1 : Rat)) = N3.frac (2256055339001) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57032083449 : Int) * 1099511627776 * (2256055339001 : Int) = (57032083449 : Int) * 1099511627776 * (2256055339001 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G035082F00LogDown - (1 : Rat)) / (q11EdgeS001G035082F00LogDown + (1 : Rat))) = N3.frac (57032083449) (2256055339001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G035082F00LogDown = ((q11EdgeS001G035082F00LogDown - (1 : Rat)) / (q11EdgeS001G035082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G035082F00LogDown = N3.frac (57032083449) (2256055339001) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G035082F00LogY = N3.frac (57032083449) (2256055339001) := rfl
  have hInt23 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57032083449 : Int) * 2256055339001 = (57032083449 : Int) * 2256055339001 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G035082F00LogDown = q11EdgeS001G035082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G035082F00LogH0 : Rat := ((119579866919991115315033675966227990992366504200493724383176051876178987085938280350350363617676491144963529933549911226581092 : Rat) / 119554389830210307505367585635137294929569961184074204819750866626665991646659699572317192629014300385387816922547169943650035)
def q11EdgeS001G035082F00LogH1 : Rat := ((23498091897124350400272580155523694636341564675512913203389015742334363419605099636656874169565765571 : Rat) / 70467243838896403818838969710821762353140616539316589949541734981543759161585000088895163274224760105)
def q11EdgeS001G035082F00LogH2 : Rat := ((923410534735160458393789572698470029268174126020334703866800732230139841312 : Rat) / 4614945048397929166639999804432572067868945101485730799931694214655146190035)
def q11EdgeS001G035082F00LogH3 : Rat := ((25918801501142063515644625323011865601185813849061 : Rat) / 181341428778657714779007040833267314077308231492007)
def q11EdgeS001G035082F00LogH4 : Rat := ((5092446958715171876916220 : Rat) / 45808071233714253285102009)
def q11EdgeS001G035082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082F00LogP1 : Rat := ((3252658542533699735601 : Rat) / 5089785692634917031678001)
def q11EdgeS001G035082F00LogP2 : Rat := ((10579787594317451772016303715264577306831201 : Rat) / 25905918396951102111286720119038187725329747356001)
def q11EdgeS001G035082F00LogP3 : Rat := ((34412436496848720007723830703506833390581879781185778624837286801 : Rat) / 131855572811369404761142851555216344796255574328163737140905548990147034001)
def q11EdgeS001G035082F00LogP4 : Rat := ((111931905540873453474643588452540858107535456424741321335758432059713481479339907102401 : Rat) / 671116607989489560179418759150683450982291586088729428090873666490892944396047619894239650230712001)
def q11EdgeS001G035082F00LogP5 : Rat := ((364076268739597196977819317403706641642316069616444969302738814039267364943409152267450000123901315732278001 : Rat) / 3415839709434580214439073875289636997987713176687834423421453332190456904190277130637634075114694296725366197787061998390001)
def q11EdgeS001G035082F00LogP6 : Rat := ((1184215785649645804754082232832078556359920804923668135843051377078210784382928425225745352353610287686246574518267332835128813601 : Rat) / 17385892081414338594480339113499541683490162432855968597690468623474585008183877789854648938599982139112470554868370598683169307362224036977450068001)
theorem q11EdgeS001G035082F00LogH6_exact : hsum (q11EdgeS001G035082F00LogY ^ 2) 6 0 = q11EdgeS001G035082F00LogH6 := by
  have hBridge1 : q11EdgeS001G035082F00LogY = N3.frac (57032083449) (2256055339001) := rfl
  have hInt2 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57032083449 : Int) * (57032083449 : Int) * (5089785692634917031678001 : Int) = (3252658542533699735601 : Int) * 2256055339001 * 2256055339001 := rfl
  have hBridge6 : (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) = N3.frac (3252658542533699735601) (5089785692634917031678001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F00LogY ^ 2) = (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) := pow_two q11EdgeS001G035082F00LogY
  have hBridge8 : (q11EdgeS001G035082F00LogY ^ 2) = N3.frac (3252658542533699735601) (5089785692634917031678001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G035082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G035082F00LogH5_exact : hsum (q11EdgeS001G035082F00LogY ^ 2) 5 1 = q11EdgeS001G035082F00LogH5 := by
  have hBridge1 : q11EdgeS001G035082F00LogY = N3.frac (57032083449) (2256055339001) := rfl
  have hInt2 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57032083449 : Int) * (57032083449 : Int) * (5089785692634917031678001 : Int) = (3252658542533699735601 : Int) * 2256055339001 * 2256055339001 := rfl
  have hBridge6 : (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) = N3.frac (3252658542533699735601) (5089785692634917031678001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F00LogY ^ 2) = (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) := pow_two q11EdgeS001G035082F00LogY
  have hBridge8 : (q11EdgeS001G035082F00LogY ^ 2) = N3.frac (3252658542533699735601) (5089785692634917031678001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3252658542533699735601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5089785692634917031678001 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G035082F00LogY ^ 2) * q11EdgeS001G035082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082F00LogY ^ 2) * q11EdgeS001G035082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082F00LogY ^ 2) * q11EdgeS001G035082F00LogH6)) = q11EdgeS001G035082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F00LogY ^ 2) 5 0 q11EdgeS001G035082F00LogH6 q11EdgeS001G035082F00LogH5 q11EdgeS001G035082F00LogH6_exact hBridge32
theorem q11EdgeS001G035082F00LogH4_exact : hsum (q11EdgeS001G035082F00LogY ^ 2) 4 2 = q11EdgeS001G035082F00LogH4 := by
  have hBridge1 : q11EdgeS001G035082F00LogY = N3.frac (57032083449) (2256055339001) := rfl
  have hInt2 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57032083449 : Int) * (57032083449 : Int) * (5089785692634917031678001 : Int) = (3252658542533699735601 : Int) * 2256055339001 * 2256055339001 := rfl
  have hBridge6 : (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) = N3.frac (3252658542533699735601) (5089785692634917031678001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F00LogY ^ 2) = (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) := pow_two q11EdgeS001G035082F00LogY
  have hBridge8 : (q11EdgeS001G035082F00LogY ^ 2) = N3.frac (3252658542533699735601) (5089785692634917031678001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F00LogH4 = N3.frac (5092446958715171876916220) (45808071233714253285102009) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3252658542533699735601 : Int) * (1 : Int) * (5089785692634917031678001 : Int) = (295696231139427248691 : Int) * 5089785692634917031678001 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G035082F00LogY ^ 2) * q11EdgeS001G035082F00LogH5) = N3.frac (295696231139427248691) (5089785692634917031678001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45808071233714253285102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5089785692634917031678001 + (295696231139427248691 : Int) * 9) * (45808071233714253285102009 : Int) = (5092446958715171876916220 : Int) * 9 * 5089785692634917031678001 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082F00LogY ^ 2) * q11EdgeS001G035082F00LogH5)) = N3.frac (5092446958715171876916220) (45808071233714253285102009) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45808071233714253285102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45808071233714253285102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5092446958715171876916220 : Int) * 45808071233714253285102009 = (5092446958715171876916220 : Int) * 45808071233714253285102009 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082F00LogY ^ 2) * q11EdgeS001G035082F00LogH5)) = q11EdgeS001G035082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F00LogY ^ 2) 4 1 q11EdgeS001G035082F00LogH5 q11EdgeS001G035082F00LogH4 q11EdgeS001G035082F00LogH5_exact hBridge32
theorem q11EdgeS001G035082F00LogH3_exact : hsum (q11EdgeS001G035082F00LogY ^ 2) 3 3 = q11EdgeS001G035082F00LogH3 := by
  have hBridge1 : q11EdgeS001G035082F00LogY = N3.frac (57032083449) (2256055339001) := rfl
  have hInt2 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57032083449 : Int) * (57032083449 : Int) * (5089785692634917031678001 : Int) = (3252658542533699735601 : Int) * 2256055339001 * 2256055339001 := rfl
  have hBridge6 : (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) = N3.frac (3252658542533699735601) (5089785692634917031678001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F00LogY ^ 2) = (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) := pow_two q11EdgeS001G035082F00LogY
  have hBridge8 : (q11EdgeS001G035082F00LogY ^ 2) = N3.frac (3252658542533699735601) (5089785692634917031678001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F00LogH3 = N3.frac (25918801501142063515644625323011865601185813849061) (181341428778657714779007040833267314077308231492007) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F00LogH4 = N3.frac (5092446958715171876916220) (45808071233714253285102009) := rfl
  have hInt19 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45808071233714253285102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25905918396951102111286720119038187725329747356001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3252658542533699735601 : Int) * (5092446958715171876916220 : Int) * (25905918396951102111286720119038187725329747356001 : Int) = (1840443455851629193986457710525410836580927580 : Int) * 5089785692634917031678001 * 45808071233714253285102009 := rfl
  have hBridge23 : ((q11EdgeS001G035082F00LogY ^ 2) * q11EdgeS001G035082F00LogH4) = N3.frac (1840443455851629193986457710525410836580927580) (25905918396951102111286720119038187725329747356001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25905918396951102111286720119038187725329747356001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (181341428778657714779007040833267314077308231492007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25905918396951102111286720119038187725329747356001 + (1840443455851629193986457710525410836580927580 : Int) * 7) * (181341428778657714779007040833267314077308231492007 : Int) = (25918801501142063515644625323011865601185813849061 : Int) * 7 * 25905918396951102111286720119038187725329747356001 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082F00LogY ^ 2) * q11EdgeS001G035082F00LogH4)) = N3.frac (25918801501142063515644625323011865601185813849061) (181341428778657714779007040833267314077308231492007) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (181341428778657714779007040833267314077308231492007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (181341428778657714779007040833267314077308231492007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25918801501142063515644625323011865601185813849061 : Int) * 181341428778657714779007040833267314077308231492007 = (25918801501142063515644625323011865601185813849061 : Int) * 181341428778657714779007040833267314077308231492007 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082F00LogY ^ 2) * q11EdgeS001G035082F00LogH4)) = q11EdgeS001G035082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F00LogY ^ 2) 3 2 q11EdgeS001G035082F00LogH4 q11EdgeS001G035082F00LogH3 q11EdgeS001G035082F00LogH4_exact hBridge32
theorem q11EdgeS001G035082F00LogH2_exact : hsum (q11EdgeS001G035082F00LogY ^ 2) 2 4 = q11EdgeS001G035082F00LogH2 := by
  have hBridge1 : q11EdgeS001G035082F00LogY = N3.frac (57032083449) (2256055339001) := rfl
  have hInt2 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57032083449 : Int) * (57032083449 : Int) * (5089785692634917031678001 : Int) = (3252658542533699735601 : Int) * 2256055339001 * 2256055339001 := rfl
  have hBridge6 : (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) = N3.frac (3252658542533699735601) (5089785692634917031678001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F00LogY ^ 2) = (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) := pow_two q11EdgeS001G035082F00LogY
  have hBridge8 : (q11EdgeS001G035082F00LogY ^ 2) = N3.frac (3252658542533699735601) (5089785692634917031678001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F00LogH2 = N3.frac (923410534735160458393789572698470029268174126020334703866800732230139841312) (4614945048397929166639999804432572067868945101485730799931694214655146190035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F00LogH3 = N3.frac (25918801501142063515644625323011865601185813849061) (181341428778657714779007040833267314077308231492007) := rfl
  have hInt19 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (181341428778657714779007040833267314077308231492007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (922989009679585833327999960886514413573789020297146159986338842931029238007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3252658542533699735601 : Int) * (25918801501142063515644625323011865601185813849061 : Int) * (922989009679585833327999960886514413573789020297146159986338842931029238007 : Int) = (84305011114925013157922362391123138877021144637708776092377859822120661 : Int) * 5089785692634917031678001 * 181341428778657714779007040833267314077308231492007 := rfl
  have hBridge23 : ((q11EdgeS001G035082F00LogY ^ 2) * q11EdgeS001G035082F00LogH3) = N3.frac (84305011114925013157922362391123138877021144637708776092377859822120661) (922989009679585833327999960886514413573789020297146159986338842931029238007) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (922989009679585833327999960886514413573789020297146159986338842931029238007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4614945048397929166639999804432572067868945101485730799931694214655146190035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 922989009679585833327999960886514413573789020297146159986338842931029238007 + (84305011114925013157922362391123138877021144637708776092377859822120661 : Int) * 5) * (4614945048397929166639999804432572067868945101485730799931694214655146190035 : Int) = (923410534735160458393789572698470029268174126020334703866800732230139841312 : Int) * 5 * 922989009679585833327999960886514413573789020297146159986338842931029238007 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082F00LogY ^ 2) * q11EdgeS001G035082F00LogH3)) = N3.frac (923410534735160458393789572698470029268174126020334703866800732230139841312) (4614945048397929166639999804432572067868945101485730799931694214655146190035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4614945048397929166639999804432572067868945101485730799931694214655146190035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4614945048397929166639999804432572067868945101485730799931694214655146190035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (923410534735160458393789572698470029268174126020334703866800732230139841312 : Int) * 4614945048397929166639999804432572067868945101485730799931694214655146190035 = (923410534735160458393789572698470029268174126020334703866800732230139841312 : Int) * 4614945048397929166639999804432572067868945101485730799931694214655146190035 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082F00LogY ^ 2) * q11EdgeS001G035082F00LogH3)) = q11EdgeS001G035082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F00LogY ^ 2) 2 3 q11EdgeS001G035082F00LogH3 q11EdgeS001G035082F00LogH2 q11EdgeS001G035082F00LogH3_exact hBridge32
theorem q11EdgeS001G035082F00LogH1_exact : hsum (q11EdgeS001G035082F00LogY ^ 2) 1 5 = q11EdgeS001G035082F00LogH1 := by
  have hBridge1 : q11EdgeS001G035082F00LogY = N3.frac (57032083449) (2256055339001) := rfl
  have hInt2 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57032083449 : Int) * (57032083449 : Int) * (5089785692634917031678001 : Int) = (3252658542533699735601 : Int) * 2256055339001 * 2256055339001 := rfl
  have hBridge6 : (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) = N3.frac (3252658542533699735601) (5089785692634917031678001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F00LogY ^ 2) = (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) := pow_two q11EdgeS001G035082F00LogY
  have hBridge8 : (q11EdgeS001G035082F00LogY ^ 2) = N3.frac (3252658542533699735601) (5089785692634917031678001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F00LogH1 = N3.frac (23498091897124350400272580155523694636341564675512913203389015742334363419605099636656874169565765571) (70467243838896403818838969710821762353140616539316589949541734981543759161585000088895163274224760105) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F00LogH2 = N3.frac (923410534735160458393789572698470029268174126020334703866800732230139841312) (4614945048397929166639999804432572067868945101485730799931694214655146190035) := rfl
  have hInt19 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4614945048397929166639999804432572067868945101485730799931694214655146190035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23489081279632134606279656570273920784380205513105529983180578327181253053861666696298387758074920035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3252658542533699735601 : Int) * (923410534735160458393789572698470029268174126020334703866800732230139841312 : Int) * (23489081279632134606279656570273920784380205513105529983180578327181253053861666696298387758074920035 : Int) = (3003539164071931330974528416591283987119720802461073402812471717703455247810980119495470496948512 : Int) * 5089785692634917031678001 * 4614945048397929166639999804432572067868945101485730799931694214655146190035 := rfl
  have hBridge23 : ((q11EdgeS001G035082F00LogY ^ 2) * q11EdgeS001G035082F00LogH2) = N3.frac (3003539164071931330974528416591283987119720802461073402812471717703455247810980119495470496948512) (23489081279632134606279656570273920784380205513105529983180578327181253053861666696298387758074920035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23489081279632134606279656570273920784380205513105529983180578327181253053861666696298387758074920035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70467243838896403818838969710821762353140616539316589949541734981543759161585000088895163274224760105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23489081279632134606279656570273920784380205513105529983180578327181253053861666696298387758074920035 + (3003539164071931330974528416591283987119720802461073402812471717703455247810980119495470496948512 : Int) * 3) * (70467243838896403818838969710821762353140616539316589949541734981543759161585000088895163274224760105 : Int) = (23498091897124350400272580155523694636341564675512913203389015742334363419605099636656874169565765571 : Int) * 3 * 23489081279632134606279656570273920784380205513105529983180578327181253053861666696298387758074920035 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082F00LogY ^ 2) * q11EdgeS001G035082F00LogH2)) = N3.frac (23498091897124350400272580155523694636341564675512913203389015742334363419605099636656874169565765571) (70467243838896403818838969710821762353140616539316589949541734981543759161585000088895163274224760105) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70467243838896403818838969710821762353140616539316589949541734981543759161585000088895163274224760105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70467243838896403818838969710821762353140616539316589949541734981543759161585000088895163274224760105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23498091897124350400272580155523694636341564675512913203389015742334363419605099636656874169565765571 : Int) * 70467243838896403818838969710821762353140616539316589949541734981543759161585000088895163274224760105 = (23498091897124350400272580155523694636341564675512913203389015742334363419605099636656874169565765571 : Int) * 70467243838896403818838969710821762353140616539316589949541734981543759161585000088895163274224760105 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082F00LogY ^ 2) * q11EdgeS001G035082F00LogH2)) = q11EdgeS001G035082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F00LogY ^ 2) 1 4 q11EdgeS001G035082F00LogH2 q11EdgeS001G035082F00LogH1 q11EdgeS001G035082F00LogH2_exact hBridge32
theorem q11EdgeS001G035082F00LogH0_exact : hsum (q11EdgeS001G035082F00LogY ^ 2) 0 6 = q11EdgeS001G035082F00LogH0 := by
  have hBridge1 : q11EdgeS001G035082F00LogY = N3.frac (57032083449) (2256055339001) := rfl
  have hInt2 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57032083449 : Int) * (57032083449 : Int) * (5089785692634917031678001 : Int) = (3252658542533699735601 : Int) * 2256055339001 * 2256055339001 := rfl
  have hBridge6 : (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) = N3.frac (3252658542533699735601) (5089785692634917031678001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F00LogY ^ 2) = (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) := pow_two q11EdgeS001G035082F00LogY
  have hBridge8 : (q11EdgeS001G035082F00LogY ^ 2) = N3.frac (3252658542533699735601) (5089785692634917031678001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F00LogH0 = N3.frac (119579866919991115315033675966227990992366504200493724383176051876178987085938280350350363617676491144963529933549911226581092) (119554389830210307505367585635137294929569961184074204819750866626665991646659699572317192629014300385387816922547169943650035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F00LogH1 = N3.frac (23498091897124350400272580155523694636341564675512913203389015742334363419605099636656874169565765571) (70467243838896403818838969710821762353140616539316589949541734981543759161585000088895163274224760105) := rfl
  have hInt19 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70467243838896403818838969710821762353140616539316589949541734981543759161585000088895163274224760105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119554389830210307505367585635137294929569961184074204819750866626665991646659699572317192629014300385387816922547169943650035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3252658542533699735601 : Int) * (23498091897124350400272580155523694636341564675512913203389015742334363419605099636656874169565765571 : Int) * (119554389830210307505367585635137294929569961184074204819750866626665991646659699572317192629014300385387816922547169943650035 : Int) = (25477089780807809666090331090696062796543016419519563425185249512995439278580778033170988662190759575713011002741282931057 : Int) * 5089785692634917031678001 * 70467243838896403818838969710821762353140616539316589949541734981543759161585000088895163274224760105 := rfl
  have hBridge23 : ((q11EdgeS001G035082F00LogY ^ 2) * q11EdgeS001G035082F00LogH1) = N3.frac (25477089780807809666090331090696062796543016419519563425185249512995439278580778033170988662190759575713011002741282931057) (119554389830210307505367585635137294929569961184074204819750866626665991646659699572317192629014300385387816922547169943650035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119554389830210307505367585635137294929569961184074204819750866626665991646659699572317192629014300385387816922547169943650035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119554389830210307505367585635137294929569961184074204819750866626665991646659699572317192629014300385387816922547169943650035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119554389830210307505367585635137294929569961184074204819750866626665991646659699572317192629014300385387816922547169943650035 + (25477089780807809666090331090696062796543016419519563425185249512995439278580778033170988662190759575713011002741282931057 : Int) * 1) * (119554389830210307505367585635137294929569961184074204819750866626665991646659699572317192629014300385387816922547169943650035 : Int) = (119579866919991115315033675966227990992366504200493724383176051876178987085938280350350363617676491144963529933549911226581092 : Int) * 1 * 119554389830210307505367585635137294929569961184074204819750866626665991646659699572317192629014300385387816922547169943650035 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082F00LogY ^ 2) * q11EdgeS001G035082F00LogH1)) = N3.frac (119579866919991115315033675966227990992366504200493724383176051876178987085938280350350363617676491144963529933549911226581092) (119554389830210307505367585635137294929569961184074204819750866626665991646659699572317192629014300385387816922547169943650035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119554389830210307505367585635137294929569961184074204819750866626665991646659699572317192629014300385387816922547169943650035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119554389830210307505367585635137294929569961184074204819750866626665991646659699572317192629014300385387816922547169943650035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119579866919991115315033675966227990992366504200493724383176051876178987085938280350350363617676491144963529933549911226581092 : Int) * 119554389830210307505367585635137294929569961184074204819750866626665991646659699572317192629014300385387816922547169943650035 = (119579866919991115315033675966227990992366504200493724383176051876178987085938280350350363617676491144963529933549911226581092 : Int) * 119554389830210307505367585635137294929569961184074204819750866626665991646659699572317192629014300385387816922547169943650035 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082F00LogY ^ 2) * q11EdgeS001G035082F00LogH1)) = q11EdgeS001G035082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F00LogY ^ 2) 0 5 q11EdgeS001G035082F00LogH1 q11EdgeS001G035082F00LogH0 q11EdgeS001G035082F00LogH1_exact hBridge32
theorem q11EdgeS001G035082F00LogP0_exact : (q11EdgeS001G035082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G035082F00LogP0 := by
  have hBridge1 : q11EdgeS001G035082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G035082F00LogP1_exact : (q11EdgeS001G035082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G035082F00LogP1 := by
  have hBridge1 : q11EdgeS001G035082F00LogP1 = N3.frac (3252658542533699735601) (5089785692634917031678001) := rfl
  have hBridge2 : q11EdgeS001G035082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082F00LogY = N3.frac (57032083449) (2256055339001) := rfl
  have hInt4 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57032083449 : Int) * (57032083449 : Int) * (5089785692634917031678001 : Int) = (3252658542533699735601 : Int) * 2256055339001 * 2256055339001 := rfl
  have hBridge8 : (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) = N3.frac (3252658542533699735601) (5089785692634917031678001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F00LogY ^ 2) = (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) := pow_two q11EdgeS001G035082F00LogY
  have hBridge10 : (q11EdgeS001G035082F00LogY ^ 2) = N3.frac (3252658542533699735601) (5089785692634917031678001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3252658542533699735601 : Int) * (5089785692634917031678001 : Int) = (3252658542533699735601 : Int) * 1 * 5089785692634917031678001 := rfl
  have hBridge15 : (q11EdgeS001G035082F00LogP0 * (q11EdgeS001G035082F00LogY ^ 2)) = N3.frac (3252658542533699735601) (5089785692634917031678001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3252658542533699735601 : Int) * 5089785692634917031678001 = (3252658542533699735601 : Int) * 5089785692634917031678001 := rfl
  have hBridge19 : (q11EdgeS001G035082F00LogP0 * (q11EdgeS001G035082F00LogY ^ 2)) = q11EdgeS001G035082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F00LogY ^ 2) 0 q11EdgeS001G035082F00LogP0 q11EdgeS001G035082F00LogP1 q11EdgeS001G035082F00LogP0_exact hBridge19
theorem q11EdgeS001G035082F00LogP2_exact : (q11EdgeS001G035082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G035082F00LogP2 := by
  have hBridge1 : q11EdgeS001G035082F00LogP2 = N3.frac (10579787594317451772016303715264577306831201) (25905918396951102111286720119038187725329747356001) := rfl
  have hBridge2 : q11EdgeS001G035082F00LogP1 = N3.frac (3252658542533699735601) (5089785692634917031678001) := rfl
  have hBridge3 : q11EdgeS001G035082F00LogY = N3.frac (57032083449) (2256055339001) := rfl
  have hInt4 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57032083449 : Int) * (57032083449 : Int) * (5089785692634917031678001 : Int) = (3252658542533699735601 : Int) * 2256055339001 * 2256055339001 := rfl
  have hBridge8 : (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) = N3.frac (3252658542533699735601) (5089785692634917031678001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F00LogY ^ 2) = (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) := pow_two q11EdgeS001G035082F00LogY
  have hBridge10 : (q11EdgeS001G035082F00LogY ^ 2) = N3.frac (3252658542533699735601) (5089785692634917031678001) := hBridge9.trans hBridge8
  have hInt11 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25905918396951102111286720119038187725329747356001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3252658542533699735601 : Int) * (3252658542533699735601 : Int) * (25905918396951102111286720119038187725329747356001 : Int) = (10579787594317451772016303715264577306831201 : Int) * 5089785692634917031678001 * 5089785692634917031678001 := rfl
  have hBridge15 : (q11EdgeS001G035082F00LogP1 * (q11EdgeS001G035082F00LogY ^ 2)) = N3.frac (10579787594317451772016303715264577306831201) (25905918396951102111286720119038187725329747356001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25905918396951102111286720119038187725329747356001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25905918396951102111286720119038187725329747356001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10579787594317451772016303715264577306831201 : Int) * 25905918396951102111286720119038187725329747356001 = (10579787594317451772016303715264577306831201 : Int) * 25905918396951102111286720119038187725329747356001 := rfl
  have hBridge19 : (q11EdgeS001G035082F00LogP1 * (q11EdgeS001G035082F00LogY ^ 2)) = q11EdgeS001G035082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F00LogY ^ 2) 1 q11EdgeS001G035082F00LogP1 q11EdgeS001G035082F00LogP2 q11EdgeS001G035082F00LogP1_exact hBridge19
theorem q11EdgeS001G035082F00LogP3_exact : (q11EdgeS001G035082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G035082F00LogP3 := by
  have hBridge1 : q11EdgeS001G035082F00LogP3 = N3.frac (34412436496848720007723830703506833390581879781185778624837286801) (131855572811369404761142851555216344796255574328163737140905548990147034001) := rfl
  have hBridge2 : q11EdgeS001G035082F00LogP2 = N3.frac (10579787594317451772016303715264577306831201) (25905918396951102111286720119038187725329747356001) := rfl
  have hBridge3 : q11EdgeS001G035082F00LogY = N3.frac (57032083449) (2256055339001) := rfl
  have hInt4 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57032083449 : Int) * (57032083449 : Int) * (5089785692634917031678001 : Int) = (3252658542533699735601 : Int) * 2256055339001 * 2256055339001 := rfl
  have hBridge8 : (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) = N3.frac (3252658542533699735601) (5089785692634917031678001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F00LogY ^ 2) = (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) := pow_two q11EdgeS001G035082F00LogY
  have hBridge10 : (q11EdgeS001G035082F00LogY ^ 2) = N3.frac (3252658542533699735601) (5089785692634917031678001) := hBridge9.trans hBridge8
  have hInt11 : (25905918396951102111286720119038187725329747356001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (131855572811369404761142851555216344796255574328163737140905548990147034001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10579787594317451772016303715264577306831201 : Int) * (3252658542533699735601 : Int) * (131855572811369404761142851555216344796255574328163737140905548990147034001 : Int) = (34412436496848720007723830703506833390581879781185778624837286801 : Int) * 25905918396951102111286720119038187725329747356001 * 5089785692634917031678001 := rfl
  have hBridge15 : (q11EdgeS001G035082F00LogP2 * (q11EdgeS001G035082F00LogY ^ 2)) = N3.frac (34412436496848720007723830703506833390581879781185778624837286801) (131855572811369404761142851555216344796255574328163737140905548990147034001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131855572811369404761142851555216344796255574328163737140905548990147034001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (131855572811369404761142851555216344796255574328163737140905548990147034001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34412436496848720007723830703506833390581879781185778624837286801 : Int) * 131855572811369404761142851555216344796255574328163737140905548990147034001 = (34412436496848720007723830703506833390581879781185778624837286801 : Int) * 131855572811369404761142851555216344796255574328163737140905548990147034001 := rfl
  have hBridge19 : (q11EdgeS001G035082F00LogP2 * (q11EdgeS001G035082F00LogY ^ 2)) = q11EdgeS001G035082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F00LogY ^ 2) 2 q11EdgeS001G035082F00LogP2 q11EdgeS001G035082F00LogP3 q11EdgeS001G035082F00LogP2_exact hBridge19
theorem q11EdgeS001G035082F00LogP4_exact : (q11EdgeS001G035082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G035082F00LogP4 := by
  have hBridge1 : q11EdgeS001G035082F00LogP4 = N3.frac (111931905540873453474643588452540858107535456424741321335758432059713481479339907102401) (671116607989489560179418759150683450982291586088729428090873666490892944396047619894239650230712001) := rfl
  have hBridge2 : q11EdgeS001G035082F00LogP3 = N3.frac (34412436496848720007723830703506833390581879781185778624837286801) (131855572811369404761142851555216344796255574328163737140905548990147034001) := rfl
  have hBridge3 : q11EdgeS001G035082F00LogY = N3.frac (57032083449) (2256055339001) := rfl
  have hInt4 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57032083449 : Int) * (57032083449 : Int) * (5089785692634917031678001 : Int) = (3252658542533699735601 : Int) * 2256055339001 * 2256055339001 := rfl
  have hBridge8 : (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) = N3.frac (3252658542533699735601) (5089785692634917031678001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F00LogY ^ 2) = (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) := pow_two q11EdgeS001G035082F00LogY
  have hBridge10 : (q11EdgeS001G035082F00LogY ^ 2) = N3.frac (3252658542533699735601) (5089785692634917031678001) := hBridge9.trans hBridge8
  have hInt11 : (131855572811369404761142851555216344796255574328163737140905548990147034001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (671116607989489560179418759150683450982291586088729428090873666490892944396047619894239650230712001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34412436496848720007723830703506833390581879781185778624837286801 : Int) * (3252658542533699735601 : Int) * (671116607989489560179418759150683450982291586088729428090873666490892944396047619894239650230712001 : Int) = (111931905540873453474643588452540858107535456424741321335758432059713481479339907102401 : Int) * 131855572811369404761142851555216344796255574328163737140905548990147034001 * 5089785692634917031678001 := rfl
  have hBridge15 : (q11EdgeS001G035082F00LogP3 * (q11EdgeS001G035082F00LogY ^ 2)) = N3.frac (111931905540873453474643588452540858107535456424741321335758432059713481479339907102401) (671116607989489560179418759150683450982291586088729428090873666490892944396047619894239650230712001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (671116607989489560179418759150683450982291586088729428090873666490892944396047619894239650230712001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (671116607989489560179418759150683450982291586088729428090873666490892944396047619894239650230712001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (111931905540873453474643588452540858107535456424741321335758432059713481479339907102401 : Int) * 671116607989489560179418759150683450982291586088729428090873666490892944396047619894239650230712001 = (111931905540873453474643588452540858107535456424741321335758432059713481479339907102401 : Int) * 671116607989489560179418759150683450982291586088729428090873666490892944396047619894239650230712001 := rfl
  have hBridge19 : (q11EdgeS001G035082F00LogP3 * (q11EdgeS001G035082F00LogY ^ 2)) = q11EdgeS001G035082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F00LogY ^ 2) 3 q11EdgeS001G035082F00LogP3 q11EdgeS001G035082F00LogP4 q11EdgeS001G035082F00LogP3_exact hBridge19
theorem q11EdgeS001G035082F00LogP5_exact : (q11EdgeS001G035082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G035082F00LogP5 := by
  have hBridge1 : q11EdgeS001G035082F00LogP5 = N3.frac (364076268739597196977819317403706641642316069616444969302738814039267364943409152267450000123901315732278001) (3415839709434580214439073875289636997987713176687834423421453332190456904190277130637634075114694296725366197787061998390001) := rfl
  have hBridge2 : q11EdgeS001G035082F00LogP4 = N3.frac (111931905540873453474643588452540858107535456424741321335758432059713481479339907102401) (671116607989489560179418759150683450982291586088729428090873666490892944396047619894239650230712001) := rfl
  have hBridge3 : q11EdgeS001G035082F00LogY = N3.frac (57032083449) (2256055339001) := rfl
  have hInt4 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57032083449 : Int) * (57032083449 : Int) * (5089785692634917031678001 : Int) = (3252658542533699735601 : Int) * 2256055339001 * 2256055339001 := rfl
  have hBridge8 : (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) = N3.frac (3252658542533699735601) (5089785692634917031678001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F00LogY ^ 2) = (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) := pow_two q11EdgeS001G035082F00LogY
  have hBridge10 : (q11EdgeS001G035082F00LogY ^ 2) = N3.frac (3252658542533699735601) (5089785692634917031678001) := hBridge9.trans hBridge8
  have hInt11 : (671116607989489560179418759150683450982291586088729428090873666490892944396047619894239650230712001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3415839709434580214439073875289636997987713176687834423421453332190456904190277130637634075114694296725366197787061998390001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111931905540873453474643588452540858107535456424741321335758432059713481479339907102401 : Int) * (3252658542533699735601 : Int) * (3415839709434580214439073875289636997987713176687834423421453332190456904190277130637634075114694296725366197787061998390001 : Int) = (364076268739597196977819317403706641642316069616444969302738814039267364943409152267450000123901315732278001 : Int) * 671116607989489560179418759150683450982291586088729428090873666490892944396047619894239650230712001 * 5089785692634917031678001 := rfl
  have hBridge15 : (q11EdgeS001G035082F00LogP4 * (q11EdgeS001G035082F00LogY ^ 2)) = N3.frac (364076268739597196977819317403706641642316069616444969302738814039267364943409152267450000123901315732278001) (3415839709434580214439073875289636997987713176687834423421453332190456904190277130637634075114694296725366197787061998390001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3415839709434580214439073875289636997987713176687834423421453332190456904190277130637634075114694296725366197787061998390001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3415839709434580214439073875289636997987713176687834423421453332190456904190277130637634075114694296725366197787061998390001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (364076268739597196977819317403706641642316069616444969302738814039267364943409152267450000123901315732278001 : Int) * 3415839709434580214439073875289636997987713176687834423421453332190456904190277130637634075114694296725366197787061998390001 = (364076268739597196977819317403706641642316069616444969302738814039267364943409152267450000123901315732278001 : Int) * 3415839709434580214439073875289636997987713176687834423421453332190456904190277130637634075114694296725366197787061998390001 := rfl
  have hBridge19 : (q11EdgeS001G035082F00LogP4 * (q11EdgeS001G035082F00LogY ^ 2)) = q11EdgeS001G035082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F00LogY ^ 2) 4 q11EdgeS001G035082F00LogP4 q11EdgeS001G035082F00LogP5 q11EdgeS001G035082F00LogP4_exact hBridge19
theorem q11EdgeS001G035082F00LogP6_exact : (q11EdgeS001G035082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G035082F00LogP6 := by
  have hBridge1 : q11EdgeS001G035082F00LogP6 = N3.frac (1184215785649645804754082232832078556359920804923668135843051377078210784382928425225745352353610287686246574518267332835128813601) (17385892081414338594480339113499541683490162432855968597690468623474585008183877789854648938599982139112470554868370598683169307362224036977450068001) := rfl
  have hBridge2 : q11EdgeS001G035082F00LogP5 = N3.frac (364076268739597196977819317403706641642316069616444969302738814039267364943409152267450000123901315732278001) (3415839709434580214439073875289636997987713176687834423421453332190456904190277130637634075114694296725366197787061998390001) := rfl
  have hBridge3 : q11EdgeS001G035082F00LogY = N3.frac (57032083449) (2256055339001) := rfl
  have hInt4 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57032083449 : Int) * (57032083449 : Int) * (5089785692634917031678001 : Int) = (3252658542533699735601 : Int) * 2256055339001 * 2256055339001 := rfl
  have hBridge8 : (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) = N3.frac (3252658542533699735601) (5089785692634917031678001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F00LogY ^ 2) = (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) := pow_two q11EdgeS001G035082F00LogY
  have hBridge10 : (q11EdgeS001G035082F00LogY ^ 2) = N3.frac (3252658542533699735601) (5089785692634917031678001) := hBridge9.trans hBridge8
  have hInt11 : (3415839709434580214439073875289636997987713176687834423421453332190456904190277130637634075114694296725366197787061998390001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17385892081414338594480339113499541683490162432855968597690468623474585008183877789854648938599982139112470554868370598683169307362224036977450068001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (364076268739597196977819317403706641642316069616444969302738814039267364943409152267450000123901315732278001 : Int) * (3252658542533699735601 : Int) * (17385892081414338594480339113499541683490162432855968597690468623474585008183877789854648938599982139112470554868370598683169307362224036977450068001 : Int) = (1184215785649645804754082232832078556359920804923668135843051377078210784382928425225745352353610287686246574518267332835128813601 : Int) * 3415839709434580214439073875289636997987713176687834423421453332190456904190277130637634075114694296725366197787061998390001 * 5089785692634917031678001 := rfl
  have hBridge15 : (q11EdgeS001G035082F00LogP5 * (q11EdgeS001G035082F00LogY ^ 2)) = N3.frac (1184215785649645804754082232832078556359920804923668135843051377078210784382928425225745352353610287686246574518267332835128813601) (17385892081414338594480339113499541683490162432855968597690468623474585008183877789854648938599982139112470554868370598683169307362224036977450068001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17385892081414338594480339113499541683490162432855968597690468623474585008183877789854648938599982139112470554868370598683169307362224036977450068001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17385892081414338594480339113499541683490162432855968597690468623474585008183877789854648938599982139112470554868370598683169307362224036977450068001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1184215785649645804754082232832078556359920804923668135843051377078210784382928425225745352353610287686246574518267332835128813601 : Int) * 17385892081414338594480339113499541683490162432855968597690468623474585008183877789854648938599982139112470554868370598683169307362224036977450068001 = (1184215785649645804754082232832078556359920804923668135843051377078210784382928425225745352353610287686246574518267332835128813601 : Int) * 17385892081414338594480339113499541683490162432855968597690468623474585008183877789854648938599982139112470554868370598683169307362224036977450068001 := rfl
  have hBridge19 : (q11EdgeS001G035082F00LogP5 * (q11EdgeS001G035082F00LogY ^ 2)) = q11EdgeS001G035082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F00LogY ^ 2) 5 q11EdgeS001G035082F00LogP5 q11EdgeS001G035082F00LogP6 q11EdgeS001G035082F00LogP5_exact hBridge19
def q11EdgeS001G035082F00LogPositive : QI := ⟨((2341972338227 : Rat) / 1099511627776), ((585493084557 : Rat) / 274877906944)⟩
theorem q11EdgeS001G035082F00LogPositive_exact : logPos q11EdgeS001G035082F00LogArgument q11EdgeS001G035082F00LogK = q11EdgeS001G035082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G035082F00LogArgument q11EdgeS001G035082F00LogK q11EdgeS001G035082F00LogDown q11EdgeS001G035082F00LogUp q11EdgeS001G035082F00LogY q11EdgeS001G035082F00LogH0 q11EdgeS001G035082F00LogP6 q11EdgeS001G035082F00LogPositive
    q11EdgeS001G035082F00LogDown_exact q11EdgeS001G035082F00LogUp_exact q11EdgeS001G035082F00LogY_exact q11EdgeS001G035082F00LogH0_exact q11EdgeS001G035082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F00LogDown = N3.frac (1156543711225) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G035082F00LogUp = N3.frac (578271855613) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G035082F00LogY = N3.frac (57032083449) (2256055339001) := rfl
  have hBridge7 : q11EdgeS001G035082F00LogH0 = N3.frac (119579866919991115315033675966227990992366504200493724383176051876178987085938280350350363617676491144963529933549911226581092) (119554389830210307505367585635137294929569961184074204819750866626665991646659699572317192629014300385387816922547169943650035) := rfl
  have hBridge8 : q11EdgeS001G035082F00LogP6 = N3.frac (1184215785649645804754082232832078556359920804923668135843051377078210784382928425225745352353610287686246574518267332835128813601) (17385892081414338594480339113499541683490162432855968597690468623474585008183877789854648938599982139112470554868370598683169307362224036977450068001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1156543711225 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1156543711224 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G035082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2256055339001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2256055339000 rfl
  have hInt15 : (0 : Int) * 2256055339001 ≤ (57032083449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57032083449 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G035082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119554389830210307505367585635137294929569961184074204819750866626665991646659699572317192629014300385387816922547169943650035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (269721319477452822130146523037196567809509077198282941516962549507786481090802682727908878731751475884432956254052480047634537779230515035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57032083449 : Int) * (119579866919991115315033675966227990992366504200493724383176051876178987085938280350350363617676491144963529933549911226581092 : Int) * (269721319477452822130146523037196567809509077198282941516962549507786481090802682727908878731751475884432956254052480047634537779230515035 : Int) = (6819888949001247894985582531951140488036266789554967116022102642260593006745525339404738894230819174465069595231827961880914785909546308 : Int) * 2256055339001 * 119554389830210307505367585635137294929569961184074204819750866626665991646659699572317192629014300385387816922547169943650035 := rfl
  have hBridge21 : (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogH0) = N3.frac (6819888949001247894985582531951140488036266789554967116022102642260593006745525339404738894230819174465069595231827961880914785909546308) (269721319477452822130146523037196567809509077198282941516962549507786481090802682727908878731751475884432956254052480047634537779230515035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (269721319477452822130146523037196567809509077198282941516962549507786481090802682727908878731751475884432956254052480047634537779230515035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (269721319477452822130146523037196567809509077198282941516962549507786481090802682727908878731751475884432956254052480047634537779230515035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (6819888949001247894985582531951140488036266789554967116022102642260593006745525339404738894230819174465069595231827961880914785909546308 : Int) * (269721319477452822130146523037196567809509077198282941516962549507786481090802682727908878731751475884432956254052480047634537779230515035 : Int) = (13639777898002495789971165063902280976072533579109934232044205284521186013491050678809477788461638348930139190463655923761829571819092616 : Int) * 1 * 269721319477452822130146523037196567809509077198282941516962549507786481090802682727908878731751475884432956254052480047634537779230515035 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogH0)) = N3.frac (13639777898002495789971165063902280976072533579109934232044205284521186013491050678809477788461638348930139190463655923761829571819092616) (269721319477452822130146523037196567809509077198282941516962549507786481090802682727908878731751475884432956254052480047634537779230515035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17385892081414338594480339113499541683490162432855968597690468623474585008183877789854648938599982139112470554868370598683169307362224036977450068001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39223534653570027149312539326135648328204528652305427135268780775999508707146070766533284649689027539187929898930192401944658855914160714844471872556546557407001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57032083449 : Int) * (1184215785649645804754082232832078556359920804923668135843051377078210784382928425225745352353610287686246574518267332835128813601 : Int) * (39223534653570027149312539326135648328204528652305427135268780775999508707146070766533284649689027539187929898930192401944658855914160714844471872556546557407001 : Int) = (67538293508793696214027578826287351830442453025437891198583174104318883254538919918468865598655010483746911767516219501143724255956598189849 : Int) * 2256055339001 * 17385892081414338594480339113499541683490162432855968597690468623474585008183877789854648938599982139112470554868370598683169307362224036977450068001 := rfl
  have hBridge31 : (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogP6) = N3.frac (67538293508793696214027578826287351830442453025437891198583174104318883254538919918468865598655010483746911767516219501143724255956598189849) (39223534653570027149312539326135648328204528652305427135268780775999508707146070766533284649689027539187929898930192401944658855914160714844471872556546557407001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2256055339001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57032083449 : Int) * (57032083449 : Int) * (5089785692634917031678001 : Int) = (3252658542533699735601 : Int) * 2256055339001 * 2256055339001 := rfl
  have hBridge36 : (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) = N3.frac (3252658542533699735601) (5089785692634917031678001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G035082F00LogY ^ 2) = (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogY) := pow_two q11EdgeS001G035082F00LogY
  have hBridge38 : (q11EdgeS001G035082F00LogY ^ 2) = N3.frac (3252658542533699735601) (5089785692634917031678001) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5089785692634917031678001 - (3252658542533699735601 : Int) * 1) * (5089785692634917031678001 : Int) = (5086533034092383331942400 : Int) * 1 * 5089785692634917031678001 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G035082F00LogY ^ 2)) = N3.frac (5086533034092383331942400) (5089785692634917031678001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39223534653570027149312539326135648328204528652305427135268780775999508707146070766533284649689027539187929898930192401944658855914160714844471872556546557407001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5089785692634917031678001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39198468614887118632306976550520781251605242275376749075277570268048383248524326613925845442430478395683376641933928987152435380080216808398360348255020541542400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5086533034092383331942400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (67538293508793696214027578826287351830442453025437891198583174104318883254538919918468865598655010483746911767516219501143724255956598189849 : Int) * 5089785692634917031678001 * (39198468614887118632306976550520781251605242275376749075277570268048383248524326613925845442430478395683376641933928987152435380080216808398360348255020541542400 : Int) = (67538293508793696214027578826287351830442453025437891198583174104318883254538919918468865598655010483746911767516219501143724255956598189849 : Int) * 39223534653570027149312539326135648328204528652305427135268780775999508707146070766533284649689027539187929898930192401944658855914160714844471872556546557407001 * (5086533034092383331942400 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogP6) / ((1 : Rat) - (q11EdgeS001G035082F00LogY ^ 2))) = N3.frac (67538293508793696214027578826287351830442453025437891198583174104318883254538919918468865598655010483746911767516219501143724255956598189849) (39198468614887118632306976550520781251605242275376749075277570268048383248524326613925845442430478395683376641933928987152435380080216808398360348255020541542400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39198468614887118632306976550520781251605242275376749075277570268048383248524326613925845442430478395683376641933928987152435380080216808398360348255020541542400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (67538293508793696214027578826287351830442453025437891198583174104318883254538919918468865598655010483746911767516219501143724255956598189849 : Int) * (19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200 : Int) = (67538293508793696214027578826287351830442453025437891198583174104318883254538919918468865598655010483746911767516219501143724255956598189849 : Int) * 1 * 39198468614887118632306976550520781251605242275376749075277570268048383248524326613925845442430478395683376641933928987152435380080216808398360348255020541542400 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogP6) / ((1 : Rat) - (q11EdgeS001G035082F00LogY ^ 2)))) = N3.frac (67538293508793696214027578826287351830442453025437891198583174104318883254538919918468865598655010483746911767516219501143724255956598189849) (19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G035082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G035082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G035082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G035082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((578271855613 : Int) * 1099511627776 - (1156543711225 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G035082F00LogUp - q11EdgeS001G035082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1156543711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1156543711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1156543711225 : Int) = (1 : Int) * 1099511627776 * (1156543711225 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G035082F00LogUp - q11EdgeS001G035082F00LogDown) / q11EdgeS001G035082F00LogDown) = N3.frac (1) (1156543711225) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (269721319477452822130146523037196567809509077198282941516962549507786481090802682727908878731751475884432956254052480047634537779230515035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((13639777898002495789971165063902280976072533579109934232044205284521186013491050678809477788461638348930139190463655923761829571819092616 : Int) * 19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200 - (67538293508793696214027578826287351830442453025437891198583174104318883254538919918468865598655010483746911767516219501143724255956598189849 : Int) * 269721319477452822130146523037196567809509077198282941516962549507786481090802682727908878731751475884432956254052480047634537779230515035) * (19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200 : Int) = (991131155083898079636833599397981129325481737766654852888965474295915739861292938827998437642769427735431462040618677478606956905395770102307370568984784343271 : Int) * 269721319477452822130146523037196567809509077198282941516962549507786481090802682727908878731751475884432956254052480047634537779230515035 * 19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogP6) / ((1 : Rat) - (q11EdgeS001G035082F00LogY ^ 2))))) = N3.frac (991131155083898079636833599397981129325481737766654852888965474295915739861292938827998437642769427735431462040618677478606956905395770102307370568984784343271) (19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G035082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (373825727604743181536741033082206547275593207124488344910407736473544914708369508876093344139389785725435034198130884048008302498628776630385974390554624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((991131155083898079636833599397981129325481737766654852888965474295915739861292938827998437642769427735431462040618677478606956905395770102307370568984784343271 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200) * (373825727604743181536741033082206547275593207124488344910407736473544914708369508876093344139389785725435034198130884048008302498628776630385974390554624000000000000000000000 : Int) = (796253073865865029963563665724171933534807801398962503667277777079126143105041018482643159783878140216756758290587820997669670174217323720233260291724377293781931789102079499 : Int) * 19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogP6) / ((1 : Rat) - (q11EdgeS001G035082F00LogY ^ 2))))) + ((q11EdgeS001G035082F00LogK : Rat) * L2.lo)) = N3.frac (796253073865865029963563665724171933534807801398962503667277777079126143105041018482643159783878140216756758290587820997669670174217323720233260291724377293781931789102079499) (373825727604743181536741033082206547275593207124488344910407736473544914708369508876093344139389785725435034198130884048008302498628776630385974390554624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (269721319477452822130146523037196567809509077198282941516962549507786481090802682727908878731751475884432956254052480047634537779230515035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((13639777898002495789971165063902280976072533579109934232044205284521186013491050678809477788461638348930139190463655923761829571819092616 : Int) * 19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200 + (67538293508793696214027578826287351830442453025437891198583174104318883254538919918468865598655010483746911767516219501143724255956598189849 : Int) * 269721319477452822130146523037196567809509077198282941516962549507786481090802682727908878731751475884432956254052480047634537779230515035) * (19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200 : Int) = (991131155083898079771910186415568521753536895419229556549850380346791522258459287036636204151847267572369193237928698446100780440428209104594819080897980722969 : Int) * 269721319477452822130146523037196567809509077198282941516962549507786481090802682727908878731751475884432956254052480047634537779230515035 * 19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogP6) / ((1 : Rat) - (q11EdgeS001G035082F00LogY ^ 2))))) = N3.frac (991131155083898079771910186415568521753536895419229556549850380346791522258459287036636204151847267572369193237928698446100780440428209104594819080897980722969) (19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1156543711225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((991131155083898079771910186415568521753536895419229556549850380346791522258459287036636204151847267572369193237928698446100780440428209104594819080897980722969 : Int) * 1156543711225 + (1 : Int) * 19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200) * (19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200 : Int) = (991131155100844464173312739912172087425880591514538910159092193063336031031289989974395947108909597364309253335367743531222668539497032684709054035804477386521 : Int) * 19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200 * 1156543711225 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogP6) / ((1 : Rat) - (q11EdgeS001G035082F00LogY ^ 2))))) + ((q11EdgeS001G035082F00LogUp - q11EdgeS001G035082F00LogDown) / q11EdgeS001G035082F00LogDown)) = N3.frac (991131155100844464173312739912172087425880591514538910159092193063336031031289989974395947108909597364309253335367743531222668539497032684709054035804477386521) (19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G035082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (373825727604743181536741033082206547275593207124488344910407736473544914708369508876093344139389785725435034198130884048008302498628776630385974390554624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((991131155100844464173312739912172087425880591514538910159092193063336031031289989974395947108909597364309253335367743531222668539497032684709054035804477386521 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200) * (373825727604743181536741033082206547275593207124488344910407736473544914708369508876093344139389785725435034198130884048008302498628776630385974390554624000000000000000000000 : Int) = (796253073866188256598452826708907835101291476756278811291093973180896265915078887107301173782652223536416307230452833808303153614559314306764524340051632891008027761590149621 : Int) * 19599234307443559316153488275260390625802621137688374537638785134024191624262163306962922721215239197841688320966964493576217690040108404199180174127510270771200 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogP6) / ((1 : Rat) - (q11EdgeS001G035082F00LogY ^ 2))))) + ((q11EdgeS001G035082F00LogUp - q11EdgeS001G035082F00LogDown) / q11EdgeS001G035082F00LogDown)) + ((q11EdgeS001G035082F00LogK : Rat) * L2.hi)) = N3.frac (796253073866188256598452826708907835101291476756278811291093973180896265915078887107301173782652223536416307230452833808303153614559314306764524340051632891008027761590149621) (373825727604743181536741033082206547275593207124488344910407736473544914708369508876093344139389785725435034198130884048008302498628776630385974390554624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (373825727604743181536741033082206547275593207124488344910407736473544914708369508876093344139389785725435034198130884048008302498628776630385974390554624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2341972338227 : Int) * 373825727604743181536741033082206547275593207124488344910407736473544914708369508876093344139389785725435034198130884048008302498628776630385974390554624000000000000000000000 ≤ (796253073865865029963563665724171933534807801398962503667277777079126143105041018482643159783878140216756758290587820997669670174217323720233260291724377293781931789102079499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10855258116367713282992238960367413661108203960096766122433129994946673843922221685430823392198311752903778132072230975964644078473468816420627579333936613427367372048564224 rfl
  have hInt114 : (796253073865865029963563665724171933534807801398962503667277777079126143105041018482643159783878140216756758290587820997669670174217323720233260291724377293781931789102079499 : Int) * 1099511627776 < ((2341972338227 : Int)+1) * 373825727604743181536741033082206547275593207124488344910407736473544914708369508876093344139389785725435034198130884048008302498628776630385974390554624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 362970469488375468253748794121839133614485003164391578787974606478598240864447287190662520747191473972531256066058653072043658420155307813965346811220687386572632627951435775 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogP6) / ((1 : Rat) - (q11EdgeS001G035082F00LogY ^ 2))))) + ((q11EdgeS001G035082F00LogK : Rat) * L2.lo))) = N3.frac (2341972338227) 1099511627776 := root129_rdn_cert (2341972338227 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (373825727604743181536741033082206547275593207124488344910407736473544914708369508876093344139389785725435034198130884048008302498628776630385974390554624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2341972338228 : Int)-1) * 373825727604743181536741033082206547275593207124488344910407736473544914708369508876093344139389785725435034198130884048008302498628776630385974390554624000000000000000000000 < (796253073866188256598452826708907835101291476756278811291093973180896265915078887107301173782652223536416307230452833808303153614559314306764524340051632891008027761590149621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366246701583907940948874459791741590315100030332201207012126615823110837543293564800918042673318708765819151262786450195527299999532584107588959232205749629383059953099472895 rfl
  have hInt118 : (796253073866188256598452826708907835101291476756278811291093973180896265915078887107301173782652223536416307230452833808303153614559314306764524340051632891008027761590149621 : Int) * 1099511627776 ≤ (2341972338228 : Int) * 373825727604743181536741033082206547275593207124488344910407736473544914708369508876093344139389785725435034198130884048008302498628776630385974390554624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7579026020835240587866573290464956960493176792287137898281120650434077165075944075175301466071076959615882935344433852481002499096192522797015158348874370616940046900527104 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogP6) / ((1 : Rat) - (q11EdgeS001G035082F00LogY ^ 2))))) + ((q11EdgeS001G035082F00LogUp - q11EdgeS001G035082F00LogDown) / q11EdgeS001G035082F00LogDown)) + ((q11EdgeS001G035082F00LogK : Rat) * L2.hi))) = N3.frac (2341972338228) 1099511627776 := root129_rup_cert (2341972338228 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G035082F00LogPositive.lo = N3.frac (2341972338227) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G035082F00LogPositive.hi = N3.frac (585493084557) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2341972338227 : Int) * 1099511627776 = (2341972338227 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogP6) / ((1 : Rat) - (q11EdgeS001G035082F00LogY ^ 2))))) + ((q11EdgeS001G035082F00LogK : Rat) * L2.lo))) = q11EdgeS001G035082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2341972338228 : Int) * 274877906944 = (585493084557 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082F00LogY * q11EdgeS001G035082F00LogP6) / ((1 : Rat) - (q11EdgeS001G035082F00LogY ^ 2))))) + ((q11EdgeS001G035082F00LogUp - q11EdgeS001G035082F00LogDown) / q11EdgeS001G035082F00LogDown)) + ((q11EdgeS001G035082F00LogK : Rat) * L2.hi))) = q11EdgeS001G035082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G035082F00LogValue : QI := ⟨((2341972338227 : Rat) / 1099511627776), ((585493084557 : Rat) / 274877906944)⟩
theorem q11EdgeS001G035082F00LogValue_exact : logI q11EdgeS001G035082F00LogArgument = q11EdgeS001G035082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G035082F00LogArgument q11EdgeS001G035082F00LogK q11EdgeS001G035082F00LogPositive q11EdgeS001G035082F00LogValue q11EdgeS001G035082F00LogK_exact q11EdgeS001G035082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F00LogArgument = N3.frac (211790510999442318555022569371560646066871241) (25168323431725661139517896296541306025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25168323431725661139517896296541306025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25168323431725661139517896296541306024999999 rfl
  have hInt7 : (0 : Int) * 25168323431725661139517896296541306025000000 < (211790510999442318555022569371560646066871241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211790510999442318555022569371560646066871240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G035082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082F00LogPositive.lo = N3.frac (2341972338227) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G035082F00LogPositive.hi = N3.frac (585493084557) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G035082F00LogValue.lo = N3.frac (2341972338227) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G035082F00LogValue.hi = N3.frac (585493084557) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2341972338227 : Int) * 1099511627776 = (2341972338227 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G035082F00LogPositive.lo = q11EdgeS001G035082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (585493084557 : Int) * 274877906944 = (585493084557 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G035082F00LogPositive.hi = q11EdgeS001G035082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G035082F00AtanMagnitude : Rat := ((14537878076060809748829 : Rat) / 663786144050000000000)
def q11EdgeS001G035082F00AtanReduced : Rat := ((663786144050000000000 : Rat) / 14537878076060809748829)
def q11EdgeS001G035082F00AtanRatio : Rat := ((663786144050000000000 : Rat) / 14537878076060809748829)
def q11EdgeS001G035082F00AtanDown : Rat := ((50202689823 : Rat) / 1099511627776)
def q11EdgeS001G035082F00AtanUp : Rat := ((1568834057 : Rat) / 34359738368)
def q11EdgeS001G035082F00AtanIndex : Nat := 0
theorem q11EdgeS001G035082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G035082F00AtanArgument = q11EdgeS001G035082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G035082F00AtanArgument = N3.frac (14537878076060809748829) (663786144050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt5 : (0 : Int) * 663786144050000000000 ≤ (14537878076060809748829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14537878076060809748829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G035082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G035082F00AtanMagnitude = N3.frac (14537878076060809748829) (663786144050000000000) := rfl
  have hInt8 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14537878076060809748829 : Int) * 663786144050000000000 = (14537878076060809748829 : Int) * 663786144050000000000 := rfl
  have hBridge11 : q11EdgeS001G035082F00AtanArgument = q11EdgeS001G035082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G035082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G035082F00AtanMagnitude = q11EdgeS001G035082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G035082F00AtanMagnitude = N3.frac (14537878076060809748829) (663786144050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt5 : (1 : Int) * 663786144050000000000 < (14537878076060809748829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13874091932010809748828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G035082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14537878076060809748829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14537878076060809748829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 663786144050000000000 * (14537878076060809748829 : Int) = (663786144050000000000 : Int) * 1 * (14537878076060809748829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G035082F00AtanMagnitude) = N3.frac (663786144050000000000) (14537878076060809748829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G035082F00AtanReduced = N3.frac (663786144050000000000) (14537878076060809748829) := rfl
  have hInt14 : (14537878076060809748829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14537878076060809748829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (663786144050000000000 : Int) * 14537878076060809748829 = (663786144050000000000 : Int) * 14537878076060809748829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G035082F00AtanMagnitude) = q11EdgeS001G035082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G035082F00AtanIndex_exact : atIdx q11EdgeS001G035082F00AtanReduced = q11EdgeS001G035082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G035082F00AtanReduced = N3.frac (663786144050000000000) (14537878076060809748829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14537878076060809748829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14537878076060809748828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (663786144050000000000 : Int) * 8 < (1 : Int) * 14537878076060809748829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9227588923660809748828 rfl
  have hBridge13 : q11EdgeS001G035082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G035082F00AtanIndex]
theorem q11EdgeS001G035082F00AtanRatio_exact : (q11EdgeS001G035082F00AtanReduced - (q11EdgeS001G035082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G035082F00AtanReduced * ((q11EdgeS001G035082F00AtanIndex : Rat) / 4)) = q11EdgeS001G035082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G035082F00AtanReduced = N3.frac (663786144050000000000) (14537878076060809748829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G035082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G035082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G035082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G035082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14537878076060809748829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14537878076060809748829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((663786144050000000000 : Int) * 1 - (0 : Int) * 14537878076060809748829) * (14537878076060809748829 : Int) = (663786144050000000000 : Int) * 14537878076060809748829 * 1 := rfl
  have hBridge16 : (q11EdgeS001G035082F00AtanReduced - ((q11EdgeS001G035082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (663786144050000000000) (14537878076060809748829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14537878076060809748829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (663786144050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14537878076060809748829 * 1 := rfl
  have hBridge22 : (q11EdgeS001G035082F00AtanReduced * ((q11EdgeS001G035082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G035082F00AtanReduced * ((q11EdgeS001G035082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14537878076060809748829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14537878076060809748829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (663786144050000000000 : Int) * 1 * (14537878076060809748829 : Int) = (663786144050000000000 : Int) * 14537878076060809748829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082F00AtanReduced - ((q11EdgeS001G035082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082F00AtanReduced * ((q11EdgeS001G035082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (663786144050000000000) (14537878076060809748829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G035082F00AtanRatio = N3.frac (663786144050000000000) (14537878076060809748829) := rfl
  have hInt35 : (14537878076060809748829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14537878076060809748829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (663786144050000000000 : Int) * 14537878076060809748829 = (663786144050000000000 : Int) * 14537878076060809748829 := rfl
  have hBridge38 : ((q11EdgeS001G035082F00AtanReduced - ((q11EdgeS001G035082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082F00AtanReduced * ((q11EdgeS001G035082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G035082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G035082F00AtanDown_exact : rdn q11EdgeS001G035082F00AtanRatio = q11EdgeS001G035082F00AtanDown := by
  have hBridge1 : q11EdgeS001G035082F00AtanRatio = N3.frac (663786144050000000000) (14537878076060809748829) := rfl
  have hInt2 : 0 < (14537878076060809748829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (50202689823 : Int) * 14537878076060809748829 ≤ (663786144050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2497083626123175532733 rfl
  have hInt4 : (663786144050000000000 : Int) * 1099511627776 < ((50202689823 : Int)+1) * 14537878076060809748829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12040794449937634216095 rfl
  have hBridge5 : (rdn q11EdgeS001G035082F00AtanRatio) = N3.frac (50202689823) 1099511627776 := root129_rdn_cert (50202689823 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082F00AtanDown = N3.frac (50202689823) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50202689823 : Int) * 1099511627776 = (50202689823 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G035082F00AtanRatio) = q11EdgeS001G035082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G035082F00AtanUp_exact : rup q11EdgeS001G035082F00AtanRatio = q11EdgeS001G035082F00AtanUp := by
  have hBridge1 : q11EdgeS001G035082F00AtanRatio = N3.frac (663786144050000000000) (14537878076060809748829) := rfl
  have hInt2 : 0 < (14537878076060809748829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((50202689824 : Int)-1) * 14537878076060809748829 < (663786144050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2497083626123175532732 rfl
  have hInt4 : (663786144050000000000 : Int) * 1099511627776 ≤ (50202689824 : Int) * 14537878076060809748829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12040794449937634216096 rfl
  have hBridge5 : (rup q11EdgeS001G035082F00AtanRatio) = N3.frac (50202689824) 1099511627776 := root129_rup_cert (50202689824 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082F00AtanUp = N3.frac (1568834057) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50202689824 : Int) * 34359738368 = (1568834057 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G035082F00AtanRatio) = q11EdgeS001G035082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G035082F00AtanH0 : Rat := ((90316018431233456264674389141646447220302350345623112859246884250119841220362716761740190761838900611070917649311840979447 : Rat) / (35 * 2 ^ 400))
def q11EdgeS001G035082F00AtanH1 : Rat := ((74666172231614703795950630889627856913529014636990138300112647339789859680736381523852794145628891 : Rat) / (105 * 2 ^ 320))
def q11EdgeS001G035082F00AtanH2 : Rat := ((12349542079054419950388253941479251570803170749748804377275623834842151287 : Rat) / (35 * 2 ^ 240))
def q11EdgeS001G035082F00AtanH3 : Rat := ((1459135893335618146979534041527185113505178630901 : Rat) / (7 * 2 ^ 160))
def q11EdgeS001G035082F00AtanH4 : Rat := ((1206863747742885617438725 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G035082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082F00AtanP1 : Rat := ((2520310065464347771329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G035082F00AtanP2 : Rat := ((6351962826080904948697213105508209274426241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G035082F00AtanP3 : Rat := ((16008915846027069028365219475633284762038910202909218163545044289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G035082F00AtanP4 : Rat := ((40347431743913716729134815162700020982546057106167678873564245828789456334499749390081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G035082F00AtanP5 : Rat := ((101688038339821482773132635619714250441204128324165973068077156011544848291014793682697275628658139408787649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G035082F00AtanP6 : Rat := ((256285386565176587310264303809763643680627608303141976592474379739330001136120118480664493977315539523688095659693515490971515521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G035082F00AtanH6_exact : hsum (-q11EdgeS001G035082F00AtanDown ^ 2) 6 0 = q11EdgeS001G035082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G035082F00AtanDown = N3.frac (50202689823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50202689823 : Int) * (50202689823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520310065464347771329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F00AtanDown ^ 2) = (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) := pow_two q11EdgeS001G035082F00AtanDown
  have hBridge8 : (q11EdgeS001G035082F00AtanDown ^ 2) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F00AtanDown ^ 2)) = N3.frac (-2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G035082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G035082F00AtanH5_exact : hsum (-q11EdgeS001G035082F00AtanDown ^ 2) 5 1 = q11EdgeS001G035082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G035082F00AtanDown = N3.frac (50202689823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50202689823 : Int) * (50202689823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520310065464347771329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F00AtanDown ^ 2) = (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) := pow_two q11EdgeS001G035082F00AtanDown
  have hBridge8 : (q11EdgeS001G035082F00AtanDown ^ 2) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F00AtanDown ^ 2)) = N3.frac (-2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2520310065464347771329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F00AtanDown ^ 2)) * q11EdgeS001G035082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082F00AtanDown ^ 2)) * q11EdgeS001G035082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082F00AtanDown ^ 2)) * q11EdgeS001G035082F00AtanH6)) = q11EdgeS001G035082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F00AtanDown ^ 2) 5 0 q11EdgeS001G035082F00AtanH6 q11EdgeS001G035082F00AtanH5 q11EdgeS001G035082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_31f3c7bc84f9ed7a : q11EdgeS001G035082F00AtanH4 = N3.frac (1206863747742885617438725) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G035082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F00AtanH4_exact : hsum (-q11EdgeS001G035082F00AtanDown ^ 2) 4 2 = q11EdgeS001G035082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G035082F00AtanDown = N3.frac (50202689823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50202689823 : Int) * (50202689823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520310065464347771329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F00AtanDown ^ 2) = (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) := pow_two q11EdgeS001G035082F00AtanDown
  have hBridge8 : (q11EdgeS001G035082F00AtanDown ^ 2) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F00AtanDown ^ 2)) = N3.frac (-2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F00AtanH4 = N3.frac (1206863747742885617438725) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_31f3c7bc84f9ed7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2520310065464347771329 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-229119096860395251939 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F00AtanDown ^ 2)) * q11EdgeS001G035082F00AtanH5) = N3.frac (-229119096860395251939) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-229119096860395251939 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1206863747742885617438725 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082F00AtanDown ^ 2)) * q11EdgeS001G035082F00AtanH5)) = N3.frac (1206863747742885617438725) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1206863747742885617438725 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1206863747742885617438725 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082F00AtanDown ^ 2)) * q11EdgeS001G035082F00AtanH5)) = q11EdgeS001G035082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F00AtanDown ^ 2) 4 1 q11EdgeS001G035082F00AtanH5 q11EdgeS001G035082F00AtanH4 q11EdgeS001G035082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6f2eb5f61d240034 : q11EdgeS001G035082F00AtanH3 = N3.frac (1459135893335618146979534041527185113505178630901) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G035082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F00AtanH3_exact : hsum (-q11EdgeS001G035082F00AtanDown ^ 2) 3 3 = q11EdgeS001G035082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G035082F00AtanDown = N3.frac (50202689823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50202689823 : Int) * (50202689823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520310065464347771329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F00AtanDown ^ 2) = (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) := pow_two q11EdgeS001G035082F00AtanDown
  have hBridge8 : (q11EdgeS001G035082F00AtanDown ^ 2) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F00AtanDown ^ 2)) = N3.frac (-2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F00AtanH3 = N3.frac (1459135893335618146979534041527185113505178630901) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6f2eb5f61d240034
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F00AtanH4 = N3.frac (1206863747742885617438725) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_31f3c7bc84f9ed7a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2520310065464347771329 : Int) * (1206863747742885617438725 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-337963427897824460592970169871129450107701725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F00AtanDown ^ 2)) * q11EdgeS001G035082F00AtanH4) = N3.frac (-337963427897824460592970169871129450107701725) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-337963427897824460592970169871129450107701725 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1459135893335618146979534041527185113505178630901 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082F00AtanDown ^ 2)) * q11EdgeS001G035082F00AtanH4)) = N3.frac (1459135893335618146979534041527185113505178630901) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1459135893335618146979534041527185113505178630901 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1459135893335618146979534041527185113505178630901 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082F00AtanDown ^ 2)) * q11EdgeS001G035082F00AtanH4)) = q11EdgeS001G035082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F00AtanDown ^ 2) 3 2 q11EdgeS001G035082F00AtanH4 q11EdgeS001G035082F00AtanH3 q11EdgeS001G035082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_feca91100f62f6af : q11EdgeS001G035082F00AtanH2 = N3.frac (12349542079054419950388253941479251570803170749748804377275623834842151287) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G035082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F00AtanH2_exact : hsum (-q11EdgeS001G035082F00AtanDown ^ 2) 2 4 = q11EdgeS001G035082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G035082F00AtanDown = N3.frac (50202689823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50202689823 : Int) * (50202689823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520310065464347771329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F00AtanDown ^ 2) = (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) := pow_two q11EdgeS001G035082F00AtanDown
  have hBridge8 : (q11EdgeS001G035082F00AtanDown ^ 2) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F00AtanDown ^ 2)) = N3.frac (-2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F00AtanH2 = N3.frac (12349542079054419950388253941479251570803170749748804377275623834842151287) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_feca91100f62f6af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F00AtanH3 = N3.frac (1459135893335618146979534041527185113505178630901) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6f2eb5f61d240034
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-2520310065464347771329 : Int) * (1459135893335618146979534041527185113505178630901 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-3677474878854071338965712744235607997843305676105665915123914841237429 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F00AtanDown ^ 2)) * q11EdgeS001G035082F00AtanH3) = N3.frac (-3677474878854071338965712744235607997843305676105665915123914841237429) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-3677474878854071338965712744235607997843305676105665915123914841237429 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12349542079054419950388253941479251570803170749748804377275623834842151287 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082F00AtanDown ^ 2)) * q11EdgeS001G035082F00AtanH3)) = N3.frac (12349542079054419950388253941479251570803170749748804377275623834842151287) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12349542079054419950388253941479251570803170749748804377275623834842151287 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12349542079054419950388253941479251570803170749748804377275623834842151287 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082F00AtanDown ^ 2)) * q11EdgeS001G035082F00AtanH3)) = q11EdgeS001G035082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F00AtanDown ^ 2) 2 3 q11EdgeS001G035082F00AtanH3 q11EdgeS001G035082F00AtanH2 q11EdgeS001G035082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fb183bd26a07a679 : q11EdgeS001G035082F00AtanH1 = N3.frac (74666172231614703795950630889627856913529014636990138300112647339789859680736381523852794145628891) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G035082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F00AtanH1_exact : hsum (-q11EdgeS001G035082F00AtanDown ^ 2) 1 5 = q11EdgeS001G035082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G035082F00AtanDown = N3.frac (50202689823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50202689823 : Int) * (50202689823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520310065464347771329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F00AtanDown ^ 2) = (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) := pow_two q11EdgeS001G035082F00AtanDown
  have hBridge8 : (q11EdgeS001G035082F00AtanDown ^ 2) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F00AtanDown ^ 2)) = N3.frac (-2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F00AtanH1 = N3.frac (74666172231614703795950630889627856913529014636990138300112647339789859680736381523852794145628891) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb183bd26a07a679
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F00AtanH2 = N3.frac (12349542079054419950388253941479251570803170749748804377275623834842151287) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_feca91100f62f6af
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-2520310065464347771329 : Int) * (12349542079054419950388253941479251570803170749748804377275623834842151287 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-31124675205716362625042942102155699188547881830902882677936311329276907195345908983626299050423 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F00AtanDown ^ 2)) * q11EdgeS001G035082F00AtanH2) = N3.frac (-31124675205716362625042942102155699188547881830902882677936311329276907195345908983626299050423) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-31124675205716362625042942102155699188547881830902882677936311329276907195345908983626299050423 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74666172231614703795950630889627856913529014636990138300112647339789859680736381523852794145628891 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082F00AtanDown ^ 2)) * q11EdgeS001G035082F00AtanH2)) = N3.frac (74666172231614703795950630889627856913529014636990138300112647339789859680736381523852794145628891) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74666172231614703795950630889627856913529014636990138300112647339789859680736381523852794145628891 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74666172231614703795950630889627856913529014636990138300112647339789859680736381523852794145628891 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082F00AtanDown ^ 2)) * q11EdgeS001G035082F00AtanH2)) = q11EdgeS001G035082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F00AtanDown ^ 2) 1 4 q11EdgeS001G035082F00AtanH2 q11EdgeS001G035082F00AtanH1 q11EdgeS001G035082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a095be19a6ffe07c : q11EdgeS001G035082F00AtanH0 = N3.frac (90316018431233456264674389141646447220302350345623112859246884250119841220362716761740190761838900611070917649311840979447) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G035082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F00AtanH0_exact : hsum (-q11EdgeS001G035082F00AtanDown ^ 2) 0 6 = q11EdgeS001G035082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G035082F00AtanDown = N3.frac (50202689823) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50202689823 : Int) * (50202689823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520310065464347771329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F00AtanDown ^ 2) = (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) := pow_two q11EdgeS001G035082F00AtanDown
  have hBridge8 : (q11EdgeS001G035082F00AtanDown ^ 2) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F00AtanDown ^ 2)) = N3.frac (-2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F00AtanH0 = N3.frac (90316018431233456264674389141646447220302350345623112859246884250119841220362716761740190761838900611070917649311840979447) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a095be19a6ffe07c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F00AtanH1 = N3.frac (74666172231614703795950630889627856913529014636990138300112647339789859680736381523852794145628891) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb183bd26a07a679
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-2520310065464347771329 : Int) * (74666172231614703795950630889627856913529014636990138300112647339789859680736381523852794145628891 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-62727301808344373282781878458968381237352403399710089826193228802825550226725050297396602965923489185693369734321288713 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F00AtanDown ^ 2)) * q11EdgeS001G035082F00AtanH1) = N3.frac (-62727301808344373282781878458968381237352403399710089826193228802825550226725050297396602965923489185693369734321288713) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-62727301808344373282781878458968381237352403399710089826193228802825550226725050297396602965923489185693369734321288713 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90316018431233456264674389141646447220302350345623112859246884250119841220362716761740190761838900611070917649311840979447 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082F00AtanDown ^ 2)) * q11EdgeS001G035082F00AtanH1)) = N3.frac (90316018431233456264674389141646447220302350345623112859246884250119841220362716761740190761838900611070917649311840979447) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90316018431233456264674389141646447220302350345623112859246884250119841220362716761740190761838900611070917649311840979447 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90316018431233456264674389141646447220302350345623112859246884250119841220362716761740190761838900611070917649311840979447 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082F00AtanDown ^ 2)) * q11EdgeS001G035082F00AtanH1)) = q11EdgeS001G035082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F00AtanDown ^ 2) 0 5 q11EdgeS001G035082F00AtanH1 q11EdgeS001G035082F00AtanH0 q11EdgeS001G035082F00AtanH1_exact hBridge33
theorem q11EdgeS001G035082F00AtanP0_exact : (q11EdgeS001G035082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G035082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G035082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cb0835ca35572028 : q11EdgeS001G035082F00AtanP1 = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G035082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F00AtanP1_exact : (q11EdgeS001G035082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G035082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G035082F00AtanP1 = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cb0835ca35572028
  have hBridge2 : q11EdgeS001G035082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082F00AtanDown = N3.frac (50202689823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50202689823 : Int) * (50202689823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520310065464347771329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F00AtanDown ^ 2) = (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) := pow_two q11EdgeS001G035082F00AtanDown
  have hBridge10 : (q11EdgeS001G035082F00AtanDown ^ 2) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2520310065464347771329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520310065464347771329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F00AtanP0 * (q11EdgeS001G035082F00AtanDown ^ 2)) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2520310065464347771329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2520310065464347771329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F00AtanP0 * (q11EdgeS001G035082F00AtanDown ^ 2)) = q11EdgeS001G035082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F00AtanDown ^ 2) 0 q11EdgeS001G035082F00AtanP0 q11EdgeS001G035082F00AtanP1 q11EdgeS001G035082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_02f1d10d479fe131 : q11EdgeS001G035082F00AtanP2 = N3.frac (6351962826080904948697213105508209274426241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G035082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F00AtanP2_exact : (q11EdgeS001G035082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G035082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G035082F00AtanP2 = N3.frac (6351962826080904948697213105508209274426241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_02f1d10d479fe131
  have hBridge2 : q11EdgeS001G035082F00AtanP1 = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cb0835ca35572028
  have hBridge3 : q11EdgeS001G035082F00AtanDown = N3.frac (50202689823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50202689823 : Int) * (50202689823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520310065464347771329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F00AtanDown ^ 2) = (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) := pow_two q11EdgeS001G035082F00AtanDown
  have hBridge10 : (q11EdgeS001G035082F00AtanDown ^ 2) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2520310065464347771329 : Int) * (2520310065464347771329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6351962826080904948697213105508209274426241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F00AtanP1 * (q11EdgeS001G035082F00AtanDown ^ 2)) = N3.frac (6351962826080904948697213105508209274426241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6351962826080904948697213105508209274426241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6351962826080904948697213105508209274426241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F00AtanP1 * (q11EdgeS001G035082F00AtanDown ^ 2)) = q11EdgeS001G035082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F00AtanDown ^ 2) 1 q11EdgeS001G035082F00AtanP1 q11EdgeS001G035082F00AtanP2 q11EdgeS001G035082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ce7baf2f708bcbd7 : q11EdgeS001G035082F00AtanP3 = N3.frac (16008915846027069028365219475633284762038910202909218163545044289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G035082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F00AtanP3_exact : (q11EdgeS001G035082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G035082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G035082F00AtanP3 = N3.frac (16008915846027069028365219475633284762038910202909218163545044289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ce7baf2f708bcbd7
  have hBridge2 : q11EdgeS001G035082F00AtanP2 = N3.frac (6351962826080904948697213105508209274426241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_02f1d10d479fe131
  have hBridge3 : q11EdgeS001G035082F00AtanDown = N3.frac (50202689823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50202689823 : Int) * (50202689823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520310065464347771329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F00AtanDown ^ 2) = (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) := pow_two q11EdgeS001G035082F00AtanDown
  have hBridge10 : (q11EdgeS001G035082F00AtanDown ^ 2) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6351962826080904948697213105508209274426241 : Int) * (2520310065464347771329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (16008915846027069028365219475633284762038910202909218163545044289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F00AtanP2 * (q11EdgeS001G035082F00AtanDown ^ 2)) = N3.frac (16008915846027069028365219475633284762038910202909218163545044289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16008915846027069028365219475633284762038910202909218163545044289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (16008915846027069028365219475633284762038910202909218163545044289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F00AtanP2 * (q11EdgeS001G035082F00AtanDown ^ 2)) = q11EdgeS001G035082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F00AtanDown ^ 2) 2 q11EdgeS001G035082F00AtanP2 q11EdgeS001G035082F00AtanP3 q11EdgeS001G035082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b76d6ffa336f92f8 : q11EdgeS001G035082F00AtanP4 = N3.frac (40347431743913716729134815162700020982546057106167678873564245828789456334499749390081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G035082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F00AtanP4_exact : (q11EdgeS001G035082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G035082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G035082F00AtanP4 = N3.frac (40347431743913716729134815162700020982546057106167678873564245828789456334499749390081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b76d6ffa336f92f8
  have hBridge2 : q11EdgeS001G035082F00AtanP3 = N3.frac (16008915846027069028365219475633284762038910202909218163545044289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ce7baf2f708bcbd7
  have hBridge3 : q11EdgeS001G035082F00AtanDown = N3.frac (50202689823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50202689823 : Int) * (50202689823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520310065464347771329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F00AtanDown ^ 2) = (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) := pow_two q11EdgeS001G035082F00AtanDown
  have hBridge10 : (q11EdgeS001G035082F00AtanDown ^ 2) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16008915846027069028365219475633284762038910202909218163545044289 : Int) * (2520310065464347771329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (40347431743913716729134815162700020982546057106167678873564245828789456334499749390081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F00AtanP3 * (q11EdgeS001G035082F00AtanDown ^ 2)) = N3.frac (40347431743913716729134815162700020982546057106167678873564245828789456334499749390081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40347431743913716729134815162700020982546057106167678873564245828789456334499749390081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (40347431743913716729134815162700020982546057106167678873564245828789456334499749390081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F00AtanP3 * (q11EdgeS001G035082F00AtanDown ^ 2)) = q11EdgeS001G035082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F00AtanDown ^ 2) 3 q11EdgeS001G035082F00AtanP3 q11EdgeS001G035082F00AtanP4 q11EdgeS001G035082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7e71a8755237524e : q11EdgeS001G035082F00AtanP5 = N3.frac (101688038339821482773132635619714250441204128324165973068077156011544848291014793682697275628658139408787649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G035082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F00AtanP5_exact : (q11EdgeS001G035082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G035082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G035082F00AtanP5 = N3.frac (101688038339821482773132635619714250441204128324165973068077156011544848291014793682697275628658139408787649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7e71a8755237524e
  have hBridge2 : q11EdgeS001G035082F00AtanP4 = N3.frac (40347431743913716729134815162700020982546057106167678873564245828789456334499749390081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b76d6ffa336f92f8
  have hBridge3 : q11EdgeS001G035082F00AtanDown = N3.frac (50202689823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50202689823 : Int) * (50202689823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520310065464347771329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F00AtanDown ^ 2) = (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) := pow_two q11EdgeS001G035082F00AtanDown
  have hBridge10 : (q11EdgeS001G035082F00AtanDown ^ 2) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40347431743913716729134815162700020982546057106167678873564245828789456334499749390081 : Int) * (2520310065464347771329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (101688038339821482773132635619714250441204128324165973068077156011544848291014793682697275628658139408787649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F00AtanP4 * (q11EdgeS001G035082F00AtanDown ^ 2)) = N3.frac (101688038339821482773132635619714250441204128324165973068077156011544848291014793682697275628658139408787649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101688038339821482773132635619714250441204128324165973068077156011544848291014793682697275628658139408787649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (101688038339821482773132635619714250441204128324165973068077156011544848291014793682697275628658139408787649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F00AtanP4 * (q11EdgeS001G035082F00AtanDown ^ 2)) = q11EdgeS001G035082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F00AtanDown ^ 2) 4 q11EdgeS001G035082F00AtanP4 q11EdgeS001G035082F00AtanP5 q11EdgeS001G035082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ee73f4e56b4fd1da : q11EdgeS001G035082F00AtanP6 = N3.frac (256285386565176587310264303809763643680627608303141976592474379739330001136120118480664493977315539523688095659693515490971515521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G035082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F00AtanP6_exact : (q11EdgeS001G035082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G035082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G035082F00AtanP6 = N3.frac (256285386565176587310264303809763643680627608303141976592474379739330001136120118480664493977315539523688095659693515490971515521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ee73f4e56b4fd1da
  have hBridge2 : q11EdgeS001G035082F00AtanP5 = N3.frac (101688038339821482773132635619714250441204128324165973068077156011544848291014793682697275628658139408787649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7e71a8755237524e
  have hBridge3 : q11EdgeS001G035082F00AtanDown = N3.frac (50202689823) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50202689823 : Int) * (50202689823 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2520310065464347771329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F00AtanDown ^ 2) = (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanDown) := pow_two q11EdgeS001G035082F00AtanDown
  have hBridge10 : (q11EdgeS001G035082F00AtanDown ^ 2) = N3.frac (2520310065464347771329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (101688038339821482773132635619714250441204128324165973068077156011544848291014793682697275628658139408787649 : Int) * (2520310065464347771329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (256285386565176587310264303809763643680627608303141976592474379739330001136120118480664493977315539523688095659693515490971515521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F00AtanP5 * (q11EdgeS001G035082F00AtanDown ^ 2)) = N3.frac (256285386565176587310264303809763643680627608303141976592474379739330001136120118480664493977315539523688095659693515490971515521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (256285386565176587310264303809763643680627608303141976592474379739330001136120118480664493977315539523688095659693515490971515521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (256285386565176587310264303809763643680627608303141976592474379739330001136120118480664493977315539523688095659693515490971515521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F00AtanP5 * (q11EdgeS001G035082F00AtanDown ^ 2)) = q11EdgeS001G035082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F00AtanDown ^ 2) 5 q11EdgeS001G035082F00AtanP5 q11EdgeS001G035082F00AtanP6 q11EdgeS001G035082F00AtanP5_exact hBridge19
def q11EdgeS001G035082F00AtanSeries : QI := ⟨((5481399092947065877418726833086495572366521709003302110314275790888345632609302354662743659687664803024022794490732860500298287634904659217583918373139817871 : Rat) / (35 * 2 ^ 520)), ((5481399093056327145959409926795990784418618651376972136450544592930594626520670623133202753410438107618681396948223266427450897750109069184681973284208204401 : Rat) / (35 * 2 ^ 520))⟩
def q11EdgeS001G035082F00AtanShifted : QI := ⟨((5481399092947065877418726833086495572366521709003302110314275790888345632609302354662743659687664803024022794490732860500298287634904659217583918373139817871 : Rat) / (35 * 2 ^ 520)), ((5481399093056327145959409926795990784418618651376972136450544592930594626520670623133202753410438107618681396948223266427450897750109069184681973284208204401 : Rat) / (35 * 2 ^ 520))⟩
def q11EdgeS001G035082F00AtanPositive : QI := ⟨((3494731569473314726200171857351311109141008295841597548680065269420256044352718523834465399707511672887968012033963217796065972851997767401672380301345930086710905890632211 : Rat) / (667572021484375 * 2 ^ 520)), ((3494731569475398719523333037637163990803625278536095456941313750995359579379905562659485124024491428464204404455978745130043978020186987544901792930684072345614413647351277 : Rat) / (667572021484375 * 2 ^ 520))⟩
def q11EdgeS001G035082F00AtanValue : QI := ⟨((838470489747 : Rat) / 549755813888), ((209617622437 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_084d707cb1c91cf5 : q11EdgeS001G035082F00AtanSeries.lo = N3.frac (5481399092947065877418726833086495572366521709003302110314275790888345632609302354662743659687664803024022794490732860500298287634904659217583918373139817871) (((35 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d142a14f8a7814c : q11EdgeS001G035082F00AtanSeries.hi = N3.frac (5481399093056327145959409926795990784418618651376972136450544592930594626520670623133202753410438107618681396948223266427450897750109069184681973284208204401) (((35 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F00AtanSeries_exact : atser q11EdgeS001G035082F00AtanRatio = q11EdgeS001G035082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G035082F00AtanRatio q11EdgeS001G035082F00AtanDown q11EdgeS001G035082F00AtanUp q11EdgeS001G035082F00AtanH0 q11EdgeS001G035082F00AtanP6 q11EdgeS001G035082F00AtanSeries
    q11EdgeS001G035082F00AtanDown_exact q11EdgeS001G035082F00AtanUp_exact q11EdgeS001G035082F00AtanH0_exact q11EdgeS001G035082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F00AtanDown = N3.frac (50202689823) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G035082F00AtanUp = N3.frac (1568834057) (34359738368) := rfl
  have hBridge6 : q11EdgeS001G035082F00AtanH0 = N3.frac (90316018431233456264674389141646447220302350345623112859246884250119841220362716761740190761838900611070917649311840979447) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a095be19a6ffe07c
  have hBridge7 : q11EdgeS001G035082F00AtanP6 = N3.frac (256285386565176587310264303809763643680627608303141976592474379739330001136120118480664493977315539523688095659693515490971515521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ee73f4e56b4fd1da
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (50202689823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50202689823 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G035082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (50202689823 : Int) * (90316018431233456264674389141646447220302350345623112859246884250119841220362716761740190761838900611070917649311840979447 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (4534107059351564260155684550170075801330779442679193980532493987387950339363879261143245790529448392472918438604378642092278259067881 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanH0) = N3.frac (4534107059351564260155684550170075801330779442679193980532493987387950339363879261143245790529448392472918438604378642092278259067881) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (50202689823 : Int) * (256285386565176587310264303809763643680627608303141976592474379739330001136120118480664493977315539523688095659693515490971515521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (12866215767899211585958876708310601402640841893612976007203117762127899640874875909754809614072423628905610627401146121437688550628993242783 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanP6) = N3.frac (12866215767899211585958876708310601402640841893612976007203117762127899640874875909754809614072423628905610627401146121437688550628993242783) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (12866215767899211585958876708310601402640841893612976007203117762127899640874875909754809614072423628905610627401146121437688550628993242783 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (989708905223016275842990516023892415587757068739459692861778289394453818528836608442677662620955663761970048261626624725976042356076403291 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanP6) / (13 : Rat)) = N3.frac (989708905223016275842990516023892415587757068739459692861778289394453818528836608442677662620955663761970048261626624725976042356076403291) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : ((4534107059351564260155684550170075801330779442679193980532493987387950339363879261143245790529448392472918438604378642092278259067881 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (989708905223016275842990516023892415587757068739459692861778289394453818528836608442677662620955663761970048261626624725976042356076403291 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((35 * 2 ^ 520 : Nat) : Int) : Int) = (5481399092947065877418726833086495572366521709003302110314275790888345632609302354662743659687664803024022794490732860500298287634904659217583918373139817871 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanH0) - ((q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanP6) / (13 : Rat))) = N3.frac (5481399092947065877418726833086495572366521709003302110314275790888345632609302354662743659687664803024022794490732860500298287634904659217583918373139817871) (((35 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt37 : ((4534107059351564260155684550170075801330779442679193980532493987387950339363879261143245790529448392472918438604378642092278259067881 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (989708905223016275842990516023892415587757068739459692861778289394453818528836608442677662620955663761970048261626624725976042356076403291 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((35 * 2 ^ 520 : Nat) : Int) : Int) = (5481399092947065946698350198697634881375857830675771201457270602650524132933782612274510956706227394011459177957629323838201665948768390035906883298488048241 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanH0) + ((q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanP6) / (13 : Rat))) = N3.frac (5481399092947065946698350198697634881375857830675771201457270602650524132933782612274510956706227394011459177957629323838201665948768390035906883298488048241) (((35 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1568834057 : Int) * 1099511627776 - (50202689823 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G035082F00AtanUp - q11EdgeS001G035082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt47 : ((5481399092947065946698350198697634881375857830675771201457270602650524132933782612274510956706227394011459177957629323838201665948768390035906883298488048241 : Int) * 1099511627776 + (1 : Int) * ((35 * 2 ^ 520 : Nat) : Int)) * (((35 * 2 ^ 520 : Nat) : Int) : Int) = (5481399093056327145959409926795990784418618651376972136450544592930594626520670623133202753410438107618681396948223266427450897750109069184681973284208204401 : Int) * ((35 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanH0) + ((q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G035082F00AtanUp - q11EdgeS001G035082F00AtanDown)) = N3.frac (5481399093056327145959409926795990784418618651376972136450544592930594626520670623133202753410438107618681396948223266427450897750109069184681973284208204401) (((35 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G035082F00AtanSeries.lo = N3.frac (5481399092947065877418726833086495572366521709003302110314275790888345632609302354662743659687664803024022794490732860500298287634904659217583918373139817871) (((35 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_084d707cb1c91cf5
  have hBridge52 : q11EdgeS001G035082F00AtanSeries.hi = N3.frac (5481399093056327145959409926795990784418618651376972136450544592930594626520670623133202753410438107618681396948223266427450897750109069184681973284208204401) (((35 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d142a14f8a7814c
  have hInt53 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt54 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt55 : (5481399092947065877418726833086495572366521709003302110314275790888345632609302354662743659687664803024022794490732860500298287634904659217583918373139817871 : Int) * ((35 * 2 ^ 520 : Nat) : Int) = (5481399092947065877418726833086495572366521709003302110314275790888345632609302354662743659687664803024022794490732860500298287634904659217583918373139817871 : Int) * ((35 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanH0) - ((q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanP6) / (13 : Rat))) = q11EdgeS001G035082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt58 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt59 : (5481399093056327145959409926795990784418618651376972136450544592930594626520670623133202753410438107618681396948223266427450897750109069184681973284208204401 : Int) * ((35 * 2 ^ 520 : Nat) : Int) = (5481399093056327145959409926795990784418618651376972136450544592930594626520670623133202753410438107618681396948223266427450897750109069184681973284208204401 : Int) * ((35 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanH0) + ((q11EdgeS001G035082F00AtanDown * q11EdgeS001G035082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G035082F00AtanUp - q11EdgeS001G035082F00AtanDown)) = q11EdgeS001G035082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a710cb6a82976b68 : q11EdgeS001G035082F00AtanShifted.lo = N3.frac (5481399092947065877418726833086495572366521709003302110314275790888345632609302354662743659687664803024022794490732860500298287634904659217583918373139817871) (((35 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fed5bcb9bea8f802 : q11EdgeS001G035082F00AtanShifted.hi = N3.frac (5481399093056327145959409926795990784418618651376972136450544592930594626520670623133202753410438107618681396948223266427450897750109069184681973284208204401) (((35 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F00AtanShifted_exact : atanS q11EdgeS001G035082F00AtanReduced = q11EdgeS001G035082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G035082F00AtanReduced q11EdgeS001G035082F00AtanRatio q11EdgeS001G035082F00AtanIndex q11EdgeS001G035082F00AtanSeries q11EdgeS001G035082F00AtanShifted
    q11EdgeS001G035082F00AtanIndex_exact q11EdgeS001G035082F00AtanRatio_exact q11EdgeS001G035082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F00AtanSeries.lo = N3.frac (5481399092947065877418726833086495572366521709003302110314275790888345632609302354662743659687664803024022794490732860500298287634904659217583918373139817871) (((35 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_084d707cb1c91cf5
  have hBridge5 : q11EdgeS001G035082F00AtanSeries.hi = N3.frac (5481399093056327145959409926795990784418618651376972136450544592930594626520670623133202753410438107618681396948223266427450897750109069184681973284208204401) (((35 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d142a14f8a7814c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt8 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt9 : ((0 : Int) * ((35 * 2 ^ 520 : Nat) : Int) + (5481399092947065877418726833086495572366521709003302110314275790888345632609302354662743659687664803024022794490732860500298287634904659217583918373139817871 : Int) * 1) * (((35 * 2 ^ 520 : Nat) : Int) : Int) = (5481399092947065877418726833086495572366521709003302110314275790888345632609302354662743659687664803024022794490732860500298287634904659217583918373139817871 : Int) * 1 * ((35 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G035082F00AtanSeries.lo) = N3.frac (5481399092947065877418726833086495572366521709003302110314275790888345632609302354662743659687664803024022794490732860500298287634904659217583918373139817871) (((35 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt13 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : ((0 : Int) * ((35 * 2 ^ 520 : Nat) : Int) + (5481399093056327145959409926795990784418618651376972136450544592930594626520670623133202753410438107618681396948223266427450897750109069184681973284208204401 : Int) * 1) * (((35 * 2 ^ 520 : Nat) : Int) : Int) = (5481399093056327145959409926795990784418618651376972136450544592930594626520670623133202753410438107618681396948223266427450897750109069184681973284208204401 : Int) * 1 * ((35 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G035082F00AtanSeries.hi) = N3.frac (5481399093056327145959409926795990784418618651376972136450544592930594626520670623133202753410438107618681396948223266427450897750109069184681973284208204401) (((35 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G035082F00AtanShifted.lo = N3.frac (5481399092947065877418726833086495572366521709003302110314275790888345632609302354662743659687664803024022794490732860500298287634904659217583918373139817871) (((35 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a710cb6a82976b68
  have hBridge17 : q11EdgeS001G035082F00AtanShifted.hi = N3.frac (5481399093056327145959409926795990784418618651376972136450544592930594626520670623133202753410438107618681396948223266427450897750109069184681973284208204401) (((35 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fed5bcb9bea8f802
  have hInt18 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt19 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt20 : (5481399092947065877418726833086495572366521709003302110314275790888345632609302354662743659687664803024022794490732860500298287634904659217583918373139817871 : Int) * ((35 * 2 ^ 520 : Nat) : Int) = (5481399092947065877418726833086495572366521709003302110314275790888345632609302354662743659687664803024022794490732860500298287634904659217583918373139817871 : Int) * ((35 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G035082F00AtanSeries.lo) = q11EdgeS001G035082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt24 : (5481399093056327145959409926795990784418618651376972136450544592930594626520670623133202753410438107618681396948223266427450897750109069184681973284208204401 : Int) * ((35 * 2 ^ 520 : Nat) : Int) = (5481399093056327145959409926795990784418618651376972136450544592930594626520670623133202753410438107618681396948223266427450897750109069184681973284208204401 : Int) * ((35 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G035082F00AtanSeries.hi) = q11EdgeS001G035082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G035082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_61ebb107bfd3b247 : q11EdgeS001G035082F00AtanPositive.lo = N3.frac (3494731569473314726200171857351311109141008295841597548680065269420256044352718523834465399707511672887968012033963217796065972851997767401672380301345930086710905890632211) (((667572021484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b44a29f00412aac : q11EdgeS001G035082F00AtanPositive.hi = N3.frac (3494731569475398719523333037637163990803625278536095456941313750995359579379905562659485124024491428464204404455978745130043978020186987544901792930684072345614413647351277) (((667572021484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F00AtanPositive_exact : atanP q11EdgeS001G035082F00AtanMagnitude = q11EdgeS001G035082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G035082F00AtanMagnitude q11EdgeS001G035082F00AtanReduced q11EdgeS001G035082F00AtanShifted q11EdgeS001G035082F00AtanPositive
    q11EdgeS001G035082F00AtanReduced_exact q11EdgeS001G035082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F00AtanMagnitude = N3.frac (14537878076060809748829) (663786144050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt7 : (1 : Int) * 663786144050000000000 < (14537878076060809748829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13874091932010809748828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G035082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G035082F00AtanShifted.lo = N3.frac (5481399092947065877418726833086495572366521709003302110314275790888345632609302354662743659687664803024022794490732860500298287634904659217583918373139817871) (((35 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a710cb6a82976b68
  have hBridge24 : q11EdgeS001G035082F00AtanShifted.hi = N3.frac (5481399093056327145959409926795990784418618651376972136450544592930594626520670623133202753410438107618681396948223266427450897750109069184681973284208204401) (((35 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fed5bcb9bea8f802
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt33 : ((157079632679489661923 : Int) * ((35 * 2 ^ 520 : Nat) : Int) - (5481399093056327145959409926795990784418618651376972136450544592930594626520670623133202753410438107618681396948223266427450897750109069184681973284208204401 : Int) * 100000000000000000000) * (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) = (3494731569473314726200171857351311109141008295841597548680065269420256044352718523834465399707511672887968012033963217796065972851997767401672380301345930086710905890632211 : Int) * 100000000000000000000 * ((35 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082F00AtanShifted.hi) = N3.frac (3494731569473314726200171857351311109141008295841597548680065269420256044352718523834465399707511672887968012033963217796065972851997767401672380301345930086710905890632211) (((667572021484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((35 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt42 : (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt43 : ((314159265358979323847 : Int) * ((35 * 2 ^ 520 : Nat) : Int) - (5481399092947065877418726833086495572366521709003302110314275790888345632609302354662743659687664803024022794490732860500298287634904659217583918373139817871 : Int) * 200000000000000000000) * (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) = (3494731569475398719523333037637163990803625278536095456941313750995359579379905562659485124024491428464204404455978745130043978020186987544901792930684072345614413647351277 : Int) * 200000000000000000000 * ((35 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082F00AtanShifted.lo) = N3.frac (3494731569475398719523333037637163990803625278536095456941313750995359579379905562659485124024491428464204404455978745130043978020186987544901792930684072345614413647351277) (((667572021484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G035082F00AtanPositive.lo = N3.frac (3494731569473314726200171857351311109141008295841597548680065269420256044352718523834465399707511672887968012033963217796065972851997767401672380301345930086710905890632211) (((667572021484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61ebb107bfd3b247
  have hBridge46 : q11EdgeS001G035082F00AtanPositive.hi = N3.frac (3494731569475398719523333037637163990803625278536095456941313750995359579379905562659485124024491428464204404455978745130043978020186987544901792930684072345614413647351277) (((667572021484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b44a29f00412aac
  have hInt47 : (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt48 : (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt49 : (3494731569473314726200171857351311109141008295841597548680065269420256044352718523834465399707511672887968012033963217796065972851997767401672380301345930086710905890632211 : Int) * ((667572021484375 * 2 ^ 520 : Nat) : Int) = (3494731569473314726200171857351311109141008295841597548680065269420256044352718523834465399707511672887968012033963217796065972851997767401672380301345930086710905890632211 : Int) * ((667572021484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082F00AtanShifted.hi) = q11EdgeS001G035082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt52 : (((667572021484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt53 : (3494731569475398719523333037637163990803625278536095456941313750995359579379905562659485124024491428464204404455978745130043978020186987544901792930684072345614413647351277 : Int) * ((667572021484375 * 2 ^ 520 : Nat) : Int) = (3494731569475398719523333037637163990803625278536095456941313750995359579379905562659485124024491428464204404455978745130043978020186987544901792930684072345614413647351277 : Int) * ((667572021484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082F00AtanShifted.lo) = q11EdgeS001G035082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G035082F00AtanValue_exact : atanI q11EdgeS001G035082F00AtanArgument = q11EdgeS001G035082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G035082F00AtanArgument q11EdgeS001G035082F00AtanMagnitude q11EdgeS001G035082F00AtanPositive q11EdgeS001G035082F00AtanValue
    q11EdgeS001G035082F00AtanMagnitude_exact q11EdgeS001G035082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F00AtanArgument = N3.frac (14537878076060809748829) (663786144050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt7 : (0 : Int) * 663786144050000000000 ≤ (14537878076060809748829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14537878076060809748829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G035082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082F00AtanPositive.lo = N3.frac (3494731569473314726200171857351311109141008295841597548680065269420256044352718523834465399707511672887968012033963217796065972851997767401672380301345930086710905890632211) (((667572021484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61ebb107bfd3b247
  have hBridge10 : q11EdgeS001G035082F00AtanPositive.hi = N3.frac (3494731569475398719523333037637163990803625278536095456941313750995359579379905562659485124024491428464204404455978745130043978020186987544901792930684072345614413647351277) (((667572021484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b44a29f00412aac
  have hInt11 : 0 < ((667572021484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 667572021484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt12 : (1676940979494 : Int) * ((667572021484375 * 2 ^ 520 : Nat) : Int) ≤ (3494731569473314726200171857351311109141008295841597548680065269420256044352718523834465399707511672887968012033963217796065972851997767401672380301345930086710905890632211 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1508138912250504259173230760016224689385772114240488748701581804828189865606318182026362778328461494450996372498623513571916441709481786902686545533180161740569346347892736 rfl
  have hInt13 : (3494731569473314726200171857351311109141008295841597548680065269420256044352718523834465399707511672887968012033963217796065972851997767401672380301345930086710905890632211 : Int) * 1099511627776 < ((1676940979494 : Int)+1) * ((667572021484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 783234513276795049836002027763094717165877317989656603936722152839103791876954006391926286299671415554624306390668536134535637872637988234643423779383038259430653652107263 rfl
  have hBridge14 : (rdn q11EdgeS001G035082F00AtanPositive.lo) = N3.frac (1676940979494) 1099511627776 := root129_rdn_cert (1676940979494 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((667572021484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 667572021484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt16 : ((1676940979496 : Int)-1) * ((667572021484375 * 2 ^ 520 : Nat) : Int) < (3494731569475398719523333037637163990803625278536095456941313750995359579379905562659485124024491428464204404455978745130043978020186987544901792930684072345614413647351277 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1508140377746469888275500873561205173283140313362779234713710040635149681029793512677254563366617280145579291338509519722534456185541357249309504831466404246991805142269951 rfl
  have hInt17 : (3494731569475398719523333037637163990803625278536095456941313750995359579379905562659485124024491428464204404455978745130043978020186987544901792930684072345614413647351277 : Int) * 1099511627776 ≤ (1676940979496 : Int) * ((667572021484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 783233047780829420733731914218114233268509118867366117924593917032143976453478675741034501261515629860041387550782529983917623396578417888020464481096795753008194857730048 rfl
  have hBridge18 : (rup q11EdgeS001G035082F00AtanPositive.hi) = N3.frac (1676940979496) 1099511627776 := root129_rup_cert (1676940979496 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G035082F00AtanValue.lo = N3.frac (838470489747) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G035082F00AtanValue.hi = N3.frac (209617622437) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1676940979494 : Int) * 549755813888 = (838470489747 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G035082F00AtanPositive.lo) = q11EdgeS001G035082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1676940979496 : Int) * 137438953472 = (209617622437 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G035082F00AtanPositive.hi) = q11EdgeS001G035082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G035082F00 : EV := ⟨⟨((429001872283 : Rat) / 1099511627776), ((429001872285 : Rat) / 1099511627776)⟩, ⟨((2341972338227 : Rat) / 2199023255552), ((585493084557 : Rat) / 549755813888)⟩, ⟨((838470489747 : Rat) / 549755813888), ((209617622437 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G035082F00AtU_exact : edge q11EdgeS001G035082F00U q11EdgeS001G035082Y = q11EdgeS001G035082F00 := by
  refine q11Edge082_exact q11EdgeS001G035082F00U q11EdgeS001G035082Y q11EdgeS001G035082F00LogArgument q11EdgeS001G035082F00AtanArgument q11EdgeS001G035082F00LogValue q11EdgeS001G035082F00AtanValue q11EdgeS001G035082F00
    q11EdgeS001G035082F00LogArgument_exact q11EdgeS001G035082F00AtanArgument_exact q11EdgeS001G035082F00LogValue_exact q11EdgeS001G035082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F00U = N3.frac (14537878076060809748829) (5016804105376814605000) := rfl
  have hBridge5 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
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
  have hInt17 : 0 < (5016804105376814605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5016804105376814604999 rfl
  have hInt18 : (0 : Int) * 5016804105376814605000 ≤ (14537878076060809748829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14537878076060809748829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G035082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003360821075362921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003360821075362920 rfl
  have hInt22 : (0 : Int) * 1003360821075362921 ≤ (132757228810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132757228810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G035082F00LogValue.lo = N3.frac (2341972338227) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G035082F00LogValue.hi = N3.frac (585493084557) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2341972338227 : Int) * (2199023255552 : Int) = (2341972338227 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F00LogValue.lo) = N3.frac (2341972338227) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (585493084557 : Int) * (549755813888 : Int) = (585493084557 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F00LogValue.hi) = N3.frac (585493084557) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G035082F00AtanValue.lo = N3.frac (838470489747) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G035082F00AtanValue.hi = N3.frac (209617622437) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2341972338227 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (142949082675 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F00LogValue.lo) - (1 : Rat)) = N3.frac (142949082675) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441282755850894468815465637478400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14537878076060809748829 : Int) * (142949082675 : Int) * (441282755850894468815465637478400 : Int) = (83127053400555465244512108217503 : Int) * 5016804105376814605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F00LogValue.lo) - (1 : Rat))) = N3.frac (83127053400555465244512108217503) (441282755850894468815465637478400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4309401912606391297026031616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (132757228810000000 : Int) * (838470489747 : Int) * (4309401912606391297026031616 : Int) = (869632958263869046961484375 : Int) * 1003360821075362921 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G035082Y * q11EdgeS001G035082F00AtanValue.lo) = N3.frac (869632958263869046961484375) (4309401912606391297026031616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441282755850894468815465637478400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4309401912606391297026031616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441282755850894468815465637478400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((83127053400555465244512108217503 : Int) * 4309401912606391297026031616 + (869632958263869046961484375 : Int) * 441282755850894468815465637478400) * (441282755850894468815465637478400 : Int) = (172177468326775655653368108217503 : Int) * 441282755850894468815465637478400 * 4309401912606391297026031616 := rfl
  have hBridge57 : ((q11EdgeS001G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F00AtanValue.lo)) = N3.frac (172177468326775655653368108217503) (441282755850894468815465637478400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((585493084557 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (35737270669 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F00LogValue.hi) - (1 : Rat)) = N3.frac (35737270669) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2758017224068090430096660234240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14537878076060809748829 : Int) * (35737270669 : Int) * (2758017224068090430096660234240000 : Int) = (519544083757106127297215878796601 : Int) * 5016804105376814605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F00LogValue.hi) - (1 : Rat))) = N3.frac (519544083757106127297215878796601) (2758017224068090430096660234240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1077350478151597824256507904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (132757228810000000 : Int) * (209617622437 : Int) * (1077350478151597824256507904 : Int) = (217408239566226553202890625 : Int) * 1003360821075362921 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G035082Y * q11EdgeS001G035082F00AtanValue.hi) = N3.frac (217408239566226553202890625) (1077350478151597824256507904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2758017224068090430096660234240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077350478151597824256507904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2758017224068090430096660234240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((519544083757106127297215878796601 : Int) * 1077350478151597824256507904 + (217408239566226553202890625 : Int) * 2758017224068090430096660234240000) * (2758017224068090430096660234240000 : Int) = (1076109177046646103496615878796601 : Int) * 2758017224068090430096660234240000 * 1077350478151597824256507904 := rfl
  have hBridge77 : ((q11EdgeS001G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F00AtanValue.hi)) = N3.frac (1076109177046646103496615878796601) (2758017224068090430096660234240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441282755850894468815465637478400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (429001872283 : Int) * 441282755850894468815465637478400 ≤ (172177468326775655653368108217503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88084330920909778468710412976128 rfl
  have hInt80 : (172177468326775655653368108217503 : Int) * 1099511627776 < ((429001872283 : Int)+1) * 441282755850894468815465637478400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 353198424929984690346755224502271 rfl
  have hBridge81 : (rdn ((q11EdgeS001G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F00AtanValue.lo))) = N3.frac (429001872283) 1099511627776 := root129_rdn_cert (429001872283 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2758017224068090430096660234240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((429001872285 : Int)-1) * 2758017224068090430096660234240000 < (1076109177046646103496615878796601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2518491924881826618689485721829375 rfl
  have hInt84 : (1076109177046646103496615878796601 : Int) * 1099511627776 ≤ (429001872285 : Int) * 2758017224068090430096660234240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239525299186263811407174512410624 rfl
  have hBridge85 : (rup ((q11EdgeS001G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F00AtanValue.hi))) = N3.frac (429001872285) 1099511627776 := root129_rup_cert (429001872285 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G035082F00.g.lo = N3.frac (429001872283) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (429001872283 : Int) * 1099511627776 = (429001872283 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F00AtanValue.lo))) = q11EdgeS001G035082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G035082F00.g.hi = N3.frac (429001872285) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (429001872285 : Int) * 1099511627776 = (429001872285 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F00AtanValue.hi))) = q11EdgeS001G035082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G035082F00.l.lo = N3.frac (2341972338227) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2341972338227 : Int) * 2199023255552 = (2341972338227 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F00LogValue.lo) = q11EdgeS001G035082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G035082F00.l.hi = N3.frac (585493084557) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (585493084557 : Int) * 549755813888 = (585493084557 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F00LogValue.hi) = q11EdgeS001G035082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G035082F00.a.lo = N3.frac (838470489747) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (838470489747 : Int) * 549755813888 = (838470489747 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G035082F00AtanValue.lo = q11EdgeS001G035082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G035082F00.a.hi = N3.frac (209617622437) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (209617622437 : Int) * 137438953472 = (209617622437 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G035082F00AtanValue.hi = q11EdgeS001G035082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G035082F00_exact : edge (q11EdgeS001G035082X + frequencyEdge 0) q11EdgeS001G035082Y = q11EdgeS001G035082F00 := by
  rw [q11EdgeS001G035082F00U_exact]
  exact q11EdgeS001G035082F00AtU_exact

end Li2Lean.P0.Q11Data
end
