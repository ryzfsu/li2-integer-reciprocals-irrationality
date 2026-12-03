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
def q11EdgeS001G035082F01U : Rat := ((19554682181437624353829 : Rat) / 5016804105376814605000)
def q11EdgeS001G035082F01LogArgument : Rat := ((382826207262066894419177185917162249786961241 : Rat) / 25168323431725661139517896296541306025000000)
def q11EdgeS001G035082F01AtanArgument : Rat := ((19554682181437624353829 : Rat) / 663786144050000000000)
theorem q11EdgeS001G035082F01U_exact : q11EdgeS001G035082X + frequencyEdge 1 = q11EdgeS001G035082F01U := by
  have hBridge1 : q11EdgeS001G035082X = N3.frac (12029476023372402446329) (5016804105376814605000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029476023372402446329 : Int) * 2 + (3 : Int) * 5016804105376814605000) * (5016804105376814605000 : Int) = (19554682181437624353829 : Int) * 5016804105376814605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G035082X + frequencyEdge 1) = N3.frac (19554682181437624353829) (5016804105376814605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G035082F01U = N3.frac (19554682181437624353829) (5016804105376814605000) := rfl
  have hInt9 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19554682181437624353829 : Int) * 5016804105376814605000 = (19554682181437624353829 : Int) * 5016804105376814605000 := rfl
  have hBridge12 : (q11EdgeS001G035082X + frequencyEdge 1) = q11EdgeS001G035082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G035082F01LogArgument_exact : q11EdgeS001G035082F01U ^ 2 + q11EdgeS001G035082Y ^ 2 = q11EdgeS001G035082F01LogArgument := by
  have hBridge1 : q11EdgeS001G035082F01U = N3.frac (19554682181437624353829) (5016804105376814605000) := rfl
  have hInt2 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19554682181437624353829 : Int) * (19554682181437624353829 : Int) * (25168323431725661139517896296541306025000000 : Int) = (382385595217034127068774685917162249786961241 : Int) * 5016804105376814605000 * 5016804105376814605000 := rfl
  have hBridge6 : (q11EdgeS001G035082F01U * q11EdgeS001G035082F01U) = N3.frac (382385595217034127068774685917162249786961241) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F01U ^ 2) = (q11EdgeS001G035082F01U * q11EdgeS001G035082F01U) := pow_two q11EdgeS001G035082F01U
  have hBridge8 : (q11EdgeS001G035082F01U ^ 2) = N3.frac (382385595217034127068774685917162249786961241) (25168323431725661139517896296541306025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((382385595217034127068774685917162249786961241 : Int) * 1006732937269026445580715851861652241 + (17624481801310694016100000000000000 : Int) * 25168323431725661139517896296541306025000000) * (25168323431725661139517896296541306025000000 : Int) = (382826207262066894419177185917162249786961241 : Int) * 25168323431725661139517896296541306025000000 * 1006732937269026445580715851861652241 := rfl
  have hBridge21 : ((q11EdgeS001G035082F01U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = N3.frac (382826207262066894419177185917162249786961241) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G035082F01LogArgument = N3.frac (382826207262066894419177185917162249786961241) (25168323431725661139517896296541306025000000) := rfl
  have hInt23 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (382826207262066894419177185917162249786961241 : Int) * 25168323431725661139517896296541306025000000 = (382826207262066894419177185917162249786961241 : Int) * 25168323431725661139517896296541306025000000 := rfl
  have hBridge26 : ((q11EdgeS001G035082F01U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = q11EdgeS001G035082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G035082F01AtanArgument_exact : q11EdgeS001G035082F01U / q11EdgeS001G035082Y = q11EdgeS001G035082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G035082F01U = N3.frac (19554682181437624353829) (5016804105376814605000) := rfl
  have hBridge2 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (132757228810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19554682181437624353829 : Int) * 1003360821075362921 * (663786144050000000000 : Int) = (19554682181437624353829 : Int) * 5016804105376814605000 * (132757228810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G035082F01U / q11EdgeS001G035082Y) = N3.frac (19554682181437624353829) (663786144050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G035082F01AtanArgument = N3.frac (19554682181437624353829) (663786144050000000000) := rfl
  have hInt10 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19554682181437624353829 : Int) * 663786144050000000000 = (19554682181437624353829 : Int) * 663786144050000000000 := rfl
  have hBridge13 : (q11EdgeS001G035082F01U / q11EdgeS001G035082Y) = q11EdgeS001G035082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G035082F01LogK : Int := 4
def q11EdgeS001G035082F01LogDown : Rat := ((522633474479 : Rat) / 549755813888)
def q11EdgeS001G035082F01LogUp : Rat := ((1045266948959 : Rat) / 1099511627776)
def q11EdgeS001G035082F01LogY : Rat := ((-27122339409 : Rat) / 1072389288367)
theorem q11EdgeS001G035082F01LogK_exact : logRed q11EdgeS001G035082F01LogArgument = q11EdgeS001G035082F01LogK := by
  have hBridge1 : q11EdgeS001G035082F01LogArgument = N3.frac (382826207262066894419177185917162249786961241) (25168323431725661139517896296541306025000000) := rfl
  have hInt2 : (25168323431725661139517896296541306025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11310003797264290753480308893810501446887639 : Int) * 382826207262066894419177185917162249786961241 + (172032351283614819366939725610952200798905959 : Int) * 25168323431725661139517896296541306025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G035082F01LogArgument.num = (382826207262066894419177185917162249786961241 : Int) ∧ q11EdgeS001G035082F01LogArgument.den = (25168323431725661139517896296541306025000000 : Nat) := N3.canonical hInt2 (-11310003797264290753480308893810501446887639) (172032351283614819366939725610952200798905959) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 382826207262066894419177185917162249786961241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (382826207262066894419177185917162249786961241 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 382826207262066894419177185917162249786961241 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25168323431725661139517896296541306025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25168323431725661139517896296541306025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25168323431725661139517896296541306025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (402693174907610578232286340744660896400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (382826207262066894419177185917162249786961241 : Int) * 1 * (402693174907610578232286340744660896400000000 : Int) = (382826207262066894419177185917162249786961241 : Int) * 25168323431725661139517896296541306025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G035082F01LogArgument / pow2z (4 : Int)) = N3.frac (382826207262066894419177185917162249786961241) (402693174907610578232286340744660896400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (402693174907610578232286340744660896400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402693174907610578232286340744660896399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (382826207262066894419177185917162249786961241 : Int) * 3 ≤ (4 : Int) * 402693174907610578232286340744660896400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 462294077844241629671613805227156836239116277 rfl
  have hBridge42 : (q11EdgeS001G035082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (402693174907610578232286340744660896400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402693174907610578232286340744660896399999999 rfl
  have hInt45 : (2 : Int) * 402693174907610578232286340744660896400000000 ≤ (382826207262066894419177185917162249786961241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343092271970979526792958876262164956560883723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G035082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G035082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G035082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 382826207262066894419177185917162249786961241 : Int) - (Nat.log2 25168323431725661139517896296541306025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G035082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G035082F01LogDown_exact : rdn (q11EdgeS001G035082F01LogArgument / pow2z q11EdgeS001G035082F01LogK) = q11EdgeS001G035082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G035082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G035082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F01LogArgument = N3.frac (382826207262066894419177185917162249786961241) (25168323431725661139517896296541306025000000) := rfl
  have hInt10 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (402693174907610578232286340744660896400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382826207262066894419177185917162249786961241 : Int) * 1 * (402693174907610578232286340744660896400000000 : Int) = (382826207262066894419177185917162249786961241 : Int) * 25168323431725661139517896296541306025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F01LogArgument / pow2z q11EdgeS001G035082F01LogK) = N3.frac (382826207262066894419177185917162249786961241) (402693174907610578232286340744660896400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (402693174907610578232286340744660896400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1045266948958 : Int) * 402693174907610578232286340744660896400000000 ≤ (382826207262066894419177185917162249786961241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139170658162525359551991849602737361331030016 rfl
  have hInt18 : (382826207262066894419177185917162249786961241 : Int) * 1099511627776 < ((1045266948958 : Int)+1) * 402693174907610578232286340744660896400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263522516745085218680294491141923535068969983 rfl
  have hBridge19 : (rdn (q11EdgeS001G035082F01LogArgument / pow2z q11EdgeS001G035082F01LogK)) = N3.frac (1045266948958) 1099511627776 := root129_rdn_cert (1045266948958 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082F01LogDown = N3.frac (522633474479) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1045266948958 : Int) * 549755813888 = (522633474479 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G035082F01LogArgument / pow2z q11EdgeS001G035082F01LogK)) = q11EdgeS001G035082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082F01LogUp_exact : rup (q11EdgeS001G035082F01LogArgument / pow2z q11EdgeS001G035082F01LogK) = q11EdgeS001G035082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G035082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G035082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F01LogArgument = N3.frac (382826207262066894419177185917162249786961241) (25168323431725661139517896296541306025000000) := rfl
  have hInt10 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (402693174907610578232286340744660896400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382826207262066894419177185917162249786961241 : Int) * 1 * (402693174907610578232286340744660896400000000 : Int) = (382826207262066894419177185917162249786961241 : Int) * 25168323431725661139517896296541306025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F01LogArgument / pow2z q11EdgeS001G035082F01LogK) = N3.frac (382826207262066894419177185917162249786961241) (402693174907610578232286340744660896400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (402693174907610578232286340744660896400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1045266948959 : Int)-1) * 402693174907610578232286340744660896400000000 < (382826207262066894419177185917162249786961241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139170658162525359551991849602737361331030015 rfl
  have hInt18 : (382826207262066894419177185917162249786961241 : Int) * 1099511627776 ≤ (1045266948959 : Int) * 402693174907610578232286340744660896400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 263522516745085218680294491141923535068969984 rfl
  have hBridge19 : (rup (q11EdgeS001G035082F01LogArgument / pow2z q11EdgeS001G035082F01LogK)) = N3.frac (1045266948959) 1099511627776 := root129_rup_cert (1045266948959 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082F01LogUp = N3.frac (1045266948959) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1045266948959 : Int) * 1099511627776 = (1045266948959 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G035082F01LogArgument / pow2z q11EdgeS001G035082F01LogK)) = q11EdgeS001G035082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082F01LogY_exact : logCoordinate q11EdgeS001G035082F01LogDown = q11EdgeS001G035082F01LogY := by
  have hBridge1 : q11EdgeS001G035082F01LogDown = N3.frac (522633474479) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((522633474479 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-27122339409 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G035082F01LogDown - (1 : Rat)) = N3.frac (-27122339409) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((522633474479 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1072389288367 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G035082F01LogDown + (1 : Rat)) = N3.frac (1072389288367) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-27122339409 : Int) * 549755813888 * (1072389288367 : Int) = (-27122339409 : Int) * 549755813888 * (1072389288367 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G035082F01LogDown - (1 : Rat)) / (q11EdgeS001G035082F01LogDown + (1 : Rat))) = N3.frac (-27122339409) (1072389288367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G035082F01LogDown = ((q11EdgeS001G035082F01LogDown - (1 : Rat)) / (q11EdgeS001G035082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G035082F01LogDown = N3.frac (-27122339409) (1072389288367) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G035082F01LogY = N3.frac (-27122339409) (1072389288367) := rfl
  have hInt23 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-27122339409 : Int) * 1072389288367 = (-27122339409 : Int) * 1072389288367 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G035082F01LogDown = q11EdgeS001G035082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G035082F01LogH0 : Rat := ((70418268786892462209211566904331379080419027196836317114049420809071930382913874895661296314065606045650018371238166790948 : Rat) / 70403251635949556739105364176292412765115961955325417961645063197518620493286404874238435374202219366163228764016410435715)
def q11EdgeS001G035082F01LogH1 : Rat := ((61242725209138518354551923712660681710065852711073602798145510114204333042052764294897907497592579 : Rat) / 183657656305271887568790980717003895537149135908112162986652121929434928259090513143588076990403305)
def q11EdgeS001G035082F01LogH2 : Rat := ((10651513613406556407940507801096357613934546298540201667651633737047147808 : Rat) / 53233233686360611104100108745832863871845204795597141238145160980613726915)
def q11EdgeS001G035082F01LogH3 : Rat := ((1323201535192575299570151955170280372585495183685 : Rat) / 9257802453919264069884199506679357355274735119047)
def q11EdgeS001G035082F01LogH4 : Rat := ((1150620657772930949728828 : Rat) / 10350169072238526133740201)
def q11EdgeS001G035082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082F01LogP1 : Rat := ((735621295016994469281 : Rat) / 1150018785804280681526689)
def q11EdgeS001G035082F01LogP2 : Rat := ((541138689682480012000942689776142852656961 : Rat) / 1322543207702752009983457072382765336467819302721)
def q11EdgeS001G035082F01LogP3 : Rat := ((398073143688025450078318500881755997260950014060641432945315041 : Rat) / 1520949533896017460117145964166653253481291565588489749661290313731820769)
def q11EdgeS001G035082F01LogP4 : Rat := ((292831081471271399391567754599998171386485475982345994588718403546743072817141755521 : Rat) / 1749120536240684643512295054447656147972848913410592028444305923137475507229433458510362638003841)
def q11EdgeS001G035082F01LogP5 : Rat := ((215412779373123680935472813800066742128938206707108558277550666710739099396259602993521881389424046650401 : Rat) / 2011521475312844478260153262179783221860456055866440513189858948500532014093897282121098153548634839033235107543326012449)
def q11EdgeS001G035082F01LogP6 : Rat := ((158462227725667356226710703557570506008656447717720872240745975431847319782346932247775782467899179756382288448377950740831681 : Rat) / 2313287484658512764852885847818993258648036568527925570174674622878528323547272065184245531389251089020689273348672764359123902319383031939751361)
theorem q11EdgeS001G035082F01LogH6_exact : hsum (q11EdgeS001G035082F01LogY ^ 2) 6 0 = q11EdgeS001G035082F01LogH6 := by
  have hBridge1 : q11EdgeS001G035082F01LogY = N3.frac (-27122339409) (1072389288367) := rfl
  have hInt2 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27122339409 : Int) * (-27122339409 : Int) * (1150018785804280681526689 : Int) = (735621295016994469281 : Int) * 1072389288367 * 1072389288367 := rfl
  have hBridge6 : (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) = N3.frac (735621295016994469281) (1150018785804280681526689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F01LogY ^ 2) = (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) := pow_two q11EdgeS001G035082F01LogY
  have hBridge8 : (q11EdgeS001G035082F01LogY ^ 2) = N3.frac (735621295016994469281) (1150018785804280681526689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G035082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G035082F01LogH5_exact : hsum (q11EdgeS001G035082F01LogY ^ 2) 5 1 = q11EdgeS001G035082F01LogH5 := by
  have hBridge1 : q11EdgeS001G035082F01LogY = N3.frac (-27122339409) (1072389288367) := rfl
  have hInt2 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27122339409 : Int) * (-27122339409 : Int) * (1150018785804280681526689 : Int) = (735621295016994469281 : Int) * 1072389288367 * 1072389288367 := rfl
  have hBridge6 : (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) = N3.frac (735621295016994469281) (1150018785804280681526689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F01LogY ^ 2) = (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) := pow_two q11EdgeS001G035082F01LogY
  have hBridge8 : (q11EdgeS001G035082F01LogY ^ 2) = N3.frac (735621295016994469281) (1150018785804280681526689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (735621295016994469281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1150018785804280681526689 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G035082F01LogY ^ 2) * q11EdgeS001G035082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082F01LogY ^ 2) * q11EdgeS001G035082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082F01LogY ^ 2) * q11EdgeS001G035082F01LogH6)) = q11EdgeS001G035082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F01LogY ^ 2) 5 0 q11EdgeS001G035082F01LogH6 q11EdgeS001G035082F01LogH5 q11EdgeS001G035082F01LogH6_exact hBridge32
theorem q11EdgeS001G035082F01LogH4_exact : hsum (q11EdgeS001G035082F01LogY ^ 2) 4 2 = q11EdgeS001G035082F01LogH4 := by
  have hBridge1 : q11EdgeS001G035082F01LogY = N3.frac (-27122339409) (1072389288367) := rfl
  have hInt2 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27122339409 : Int) * (-27122339409 : Int) * (1150018785804280681526689 : Int) = (735621295016994469281 : Int) * 1072389288367 * 1072389288367 := rfl
  have hBridge6 : (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) = N3.frac (735621295016994469281) (1150018785804280681526689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F01LogY ^ 2) = (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) := pow_two q11EdgeS001G035082F01LogY
  have hBridge8 : (q11EdgeS001G035082F01LogY ^ 2) = N3.frac (735621295016994469281) (1150018785804280681526689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F01LogH4 = N3.frac (1150620657772930949728828) (10350169072238526133740201) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (735621295016994469281 : Int) * (1 : Int) * (1150018785804280681526689 : Int) = (66874663183363133571 : Int) * 1150018785804280681526689 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G035082F01LogY ^ 2) * q11EdgeS001G035082F01LogH5) = N3.frac (66874663183363133571) (1150018785804280681526689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10350169072238526133740201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1150018785804280681526689 + (66874663183363133571 : Int) * 9) * (10350169072238526133740201 : Int) = (1150620657772930949728828 : Int) * 9 * 1150018785804280681526689 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082F01LogY ^ 2) * q11EdgeS001G035082F01LogH5)) = N3.frac (1150620657772930949728828) (10350169072238526133740201) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10350169072238526133740201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10350169072238526133740201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1150620657772930949728828 : Int) * 10350169072238526133740201 = (1150620657772930949728828 : Int) * 10350169072238526133740201 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082F01LogY ^ 2) * q11EdgeS001G035082F01LogH5)) = q11EdgeS001G035082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F01LogY ^ 2) 4 1 q11EdgeS001G035082F01LogH5 q11EdgeS001G035082F01LogH4 q11EdgeS001G035082F01LogH5_exact hBridge32
theorem q11EdgeS001G035082F01LogH3_exact : hsum (q11EdgeS001G035082F01LogY ^ 2) 3 3 = q11EdgeS001G035082F01LogH3 := by
  have hBridge1 : q11EdgeS001G035082F01LogY = N3.frac (-27122339409) (1072389288367) := rfl
  have hInt2 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27122339409 : Int) * (-27122339409 : Int) * (1150018785804280681526689 : Int) = (735621295016994469281 : Int) * 1072389288367 * 1072389288367 := rfl
  have hBridge6 : (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) = N3.frac (735621295016994469281) (1150018785804280681526689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F01LogY ^ 2) = (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) := pow_two q11EdgeS001G035082F01LogY
  have hBridge8 : (q11EdgeS001G035082F01LogY ^ 2) = N3.frac (735621295016994469281) (1150018785804280681526689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F01LogH3 = N3.frac (1323201535192575299570151955170280372585495183685) (9257802453919264069884199506679357355274735119047) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F01LogH4 = N3.frac (1150620657772930949728828) (10350169072238526133740201) := rfl
  have hInt19 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10350169072238526133740201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1322543207702752009983457072382765336467819302721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (735621295016994469281 : Int) * (1150620657772930949728828 : Int) * (1322543207702752009983457072382765336467819302721 : Int) = (94046784260469940956411826787862302525125852 : Int) * 1150018785804280681526689 * 10350169072238526133740201 := rfl
  have hBridge23 : ((q11EdgeS001G035082F01LogY ^ 2) * q11EdgeS001G035082F01LogH4) = N3.frac (94046784260469940956411826787862302525125852) (1322543207702752009983457072382765336467819302721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1322543207702752009983457072382765336467819302721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9257802453919264069884199506679357355274735119047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1322543207702752009983457072382765336467819302721 + (94046784260469940956411826787862302525125852 : Int) * 7) * (9257802453919264069884199506679357355274735119047 : Int) = (1323201535192575299570151955170280372585495183685 : Int) * 7 * 1322543207702752009983457072382765336467819302721 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082F01LogY ^ 2) * q11EdgeS001G035082F01LogH4)) = N3.frac (1323201535192575299570151955170280372585495183685) (9257802453919264069884199506679357355274735119047) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9257802453919264069884199506679357355274735119047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9257802453919264069884199506679357355274735119047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1323201535192575299570151955170280372585495183685 : Int) * 9257802453919264069884199506679357355274735119047 = (1323201535192575299570151955170280372585495183685 : Int) * 9257802453919264069884199506679357355274735119047 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082F01LogY ^ 2) * q11EdgeS001G035082F01LogH4)) = q11EdgeS001G035082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F01LogY ^ 2) 3 2 q11EdgeS001G035082F01LogH4 q11EdgeS001G035082F01LogH3 q11EdgeS001G035082F01LogH4_exact hBridge32
theorem q11EdgeS001G035082F01LogH2_exact : hsum (q11EdgeS001G035082F01LogY ^ 2) 2 4 = q11EdgeS001G035082F01LogH2 := by
  have hBridge1 : q11EdgeS001G035082F01LogY = N3.frac (-27122339409) (1072389288367) := rfl
  have hInt2 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27122339409 : Int) * (-27122339409 : Int) * (1150018785804280681526689 : Int) = (735621295016994469281 : Int) * 1072389288367 * 1072389288367 := rfl
  have hBridge6 : (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) = N3.frac (735621295016994469281) (1150018785804280681526689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F01LogY ^ 2) = (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) := pow_two q11EdgeS001G035082F01LogY
  have hBridge8 : (q11EdgeS001G035082F01LogY ^ 2) = N3.frac (735621295016994469281) (1150018785804280681526689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F01LogH2 = N3.frac (10651513613406556407940507801096357613934546298540201667651633737047147808) (53233233686360611104100108745832863871845204795597141238145160980613726915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F01LogH3 = N3.frac (1323201535192575299570151955170280372585495183685) (9257802453919264069884199506679357355274735119047) := rfl
  have hInt19 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9257802453919264069884199506679357355274735119047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10646646737272122220820021749166572774369040959119428247629032196122745383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (735621295016994469281 : Int) * (1323201535192575299570151955170280372585495183685 : Int) * (10646646737272122220820021749166572774369040959119428247629032196122745383 : Int) = (973375226886837424097210385956967913101067884154684004520308184880485 : Int) * 1150018785804280681526689 * 9257802453919264069884199506679357355274735119047 := rfl
  have hBridge23 : ((q11EdgeS001G035082F01LogY ^ 2) * q11EdgeS001G035082F01LogH3) = N3.frac (973375226886837424097210385956967913101067884154684004520308184880485) (10646646737272122220820021749166572774369040959119428247629032196122745383) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10646646737272122220820021749166572774369040959119428247629032196122745383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53233233686360611104100108745832863871845204795597141238145160980613726915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10646646737272122220820021749166572774369040959119428247629032196122745383 + (973375226886837424097210385956967913101067884154684004520308184880485 : Int) * 5) * (53233233686360611104100108745832863871845204795597141238145160980613726915 : Int) = (10651513613406556407940507801096357613934546298540201667651633737047147808 : Int) * 5 * 10646646737272122220820021749166572774369040959119428247629032196122745383 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082F01LogY ^ 2) * q11EdgeS001G035082F01LogH3)) = N3.frac (10651513613406556407940507801096357613934546298540201667651633737047147808) (53233233686360611104100108745832863871845204795597141238145160980613726915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53233233686360611104100108745832863871845204795597141238145160980613726915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53233233686360611104100108745832863871845204795597141238145160980613726915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10651513613406556407940507801096357613934546298540201667651633737047147808 : Int) * 53233233686360611104100108745832863871845204795597141238145160980613726915 = (10651513613406556407940507801096357613934546298540201667651633737047147808 : Int) * 53233233686360611104100108745832863871845204795597141238145160980613726915 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082F01LogY ^ 2) * q11EdgeS001G035082F01LogH3)) = q11EdgeS001G035082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F01LogY ^ 2) 2 3 q11EdgeS001G035082F01LogH3 q11EdgeS001G035082F01LogH2 q11EdgeS001G035082F01LogH3_exact hBridge32
theorem q11EdgeS001G035082F01LogH1_exact : hsum (q11EdgeS001G035082F01LogY ^ 2) 1 5 = q11EdgeS001G035082F01LogH1 := by
  have hBridge1 : q11EdgeS001G035082F01LogY = N3.frac (-27122339409) (1072389288367) := rfl
  have hInt2 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27122339409 : Int) * (-27122339409 : Int) * (1150018785804280681526689 : Int) = (735621295016994469281 : Int) * 1072389288367 * 1072389288367 := rfl
  have hBridge6 : (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) = N3.frac (735621295016994469281) (1150018785804280681526689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F01LogY ^ 2) = (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) := pow_two q11EdgeS001G035082F01LogY
  have hBridge8 : (q11EdgeS001G035082F01LogY ^ 2) = N3.frac (735621295016994469281) (1150018785804280681526689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F01LogH1 = N3.frac (61242725209138518354551923712660681710065852711073602798145510114204333042052764294897907497592579) (183657656305271887568790980717003895537149135908112162986652121929434928259090513143588076990403305) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F01LogH2 = N3.frac (10651513613406556407940507801096357613934546298540201667651633737047147808) (53233233686360611104100108745832863871845204795597141238145160980613726915) := rfl
  have hInt19 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53233233686360611104100108745832863871845204795597141238145160980613726915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61219218768423962522930326905667965179049711969370720995550707309811642753030171047862692330134435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (735621295016994469281 : Int) * (10651513613406556407940507801096357613934546298540201667651633737047147808 : Int) * (61219218768423962522930326905667965179049711969370720995550707309811642753030171047862692330134435 : Int) = (7835480238185277207198935664238843672046913900960600864934268130896763007531082345071722486048 : Int) * 1150018785804280681526689 * 53233233686360611104100108745832863871845204795597141238145160980613726915 := rfl
  have hBridge23 : ((q11EdgeS001G035082F01LogY ^ 2) * q11EdgeS001G035082F01LogH2) = N3.frac (7835480238185277207198935664238843672046913900960600864934268130896763007531082345071722486048) (61219218768423962522930326905667965179049711969370720995550707309811642753030171047862692330134435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61219218768423962522930326905667965179049711969370720995550707309811642753030171047862692330134435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (183657656305271887568790980717003895537149135908112162986652121929434928259090513143588076990403305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61219218768423962522930326905667965179049711969370720995550707309811642753030171047862692330134435 + (7835480238185277207198935664238843672046913900960600864934268130896763007531082345071722486048 : Int) * 3) * (183657656305271887568790980717003895537149135908112162986652121929434928259090513143588076990403305 : Int) = (61242725209138518354551923712660681710065852711073602798145510114204333042052764294897907497592579 : Int) * 3 * 61219218768423962522930326905667965179049711969370720995550707309811642753030171047862692330134435 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082F01LogY ^ 2) * q11EdgeS001G035082F01LogH2)) = N3.frac (61242725209138518354551923712660681710065852711073602798145510114204333042052764294897907497592579) (183657656305271887568790980717003895537149135908112162986652121929434928259090513143588076990403305) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (183657656305271887568790980717003895537149135908112162986652121929434928259090513143588076990403305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (183657656305271887568790980717003895537149135908112162986652121929434928259090513143588076990403305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61242725209138518354551923712660681710065852711073602798145510114204333042052764294897907497592579 : Int) * 183657656305271887568790980717003895537149135908112162986652121929434928259090513143588076990403305 = (61242725209138518354551923712660681710065852711073602798145510114204333042052764294897907497592579 : Int) * 183657656305271887568790980717003895537149135908112162986652121929434928259090513143588076990403305 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082F01LogY ^ 2) * q11EdgeS001G035082F01LogH2)) = q11EdgeS001G035082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F01LogY ^ 2) 1 4 q11EdgeS001G035082F01LogH2 q11EdgeS001G035082F01LogH1 q11EdgeS001G035082F01LogH2_exact hBridge32
theorem q11EdgeS001G035082F01LogH0_exact : hsum (q11EdgeS001G035082F01LogY ^ 2) 0 6 = q11EdgeS001G035082F01LogH0 := by
  have hBridge1 : q11EdgeS001G035082F01LogY = N3.frac (-27122339409) (1072389288367) := rfl
  have hInt2 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27122339409 : Int) * (-27122339409 : Int) * (1150018785804280681526689 : Int) = (735621295016994469281 : Int) * 1072389288367 * 1072389288367 := rfl
  have hBridge6 : (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) = N3.frac (735621295016994469281) (1150018785804280681526689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F01LogY ^ 2) = (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) := pow_two q11EdgeS001G035082F01LogY
  have hBridge8 : (q11EdgeS001G035082F01LogY ^ 2) = N3.frac (735621295016994469281) (1150018785804280681526689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F01LogH0 = N3.frac (70418268786892462209211566904331379080419027196836317114049420809071930382913874895661296314065606045650018371238166790948) (70403251635949556739105364176292412765115961955325417961645063197518620493286404874238435374202219366163228764016410435715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F01LogH1 = N3.frac (61242725209138518354551923712660681710065852711073602798145510114204333042052764294897907497592579) (183657656305271887568790980717003895537149135908112162986652121929434928259090513143588076990403305) := rfl
  have hInt19 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (183657656305271887568790980717003895537149135908112162986652121929434928259090513143588076990403305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70403251635949556739105364176292412765115961955325417961645063197518620493286404874238435374202219366163228764016410435715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (735621295016994469281 : Int) * (61242725209138518354551923712660681710065852711073602798145510114204333042052764294897907497592579 : Int) * (70403251635949556739105364176292412765115961955325417961645063197518620493286404874238435374202219366163228764016410435715 : Int) = (15017150942905470106202728038966315303065241510899152404357611553309889627470021422860939863386679486789607221756355233 : Int) * 1150018785804280681526689 * 183657656305271887568790980717003895537149135908112162986652121929434928259090513143588076990403305 := rfl
  have hBridge23 : ((q11EdgeS001G035082F01LogY ^ 2) * q11EdgeS001G035082F01LogH1) = N3.frac (15017150942905470106202728038966315303065241510899152404357611553309889627470021422860939863386679486789607221756355233) (70403251635949556739105364176292412765115961955325417961645063197518620493286404874238435374202219366163228764016410435715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70403251635949556739105364176292412765115961955325417961645063197518620493286404874238435374202219366163228764016410435715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70403251635949556739105364176292412765115961955325417961645063197518620493286404874238435374202219366163228764016410435715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70403251635949556739105364176292412765115961955325417961645063197518620493286404874238435374202219366163228764016410435715 + (15017150942905470106202728038966315303065241510899152404357611553309889627470021422860939863386679486789607221756355233 : Int) * 1) * (70403251635949556739105364176292412765115961955325417961645063197518620493286404874238435374202219366163228764016410435715 : Int) = (70418268786892462209211566904331379080419027196836317114049420809071930382913874895661296314065606045650018371238166790948 : Int) * 1 * 70403251635949556739105364176292412765115961955325417961645063197518620493286404874238435374202219366163228764016410435715 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082F01LogY ^ 2) * q11EdgeS001G035082F01LogH1)) = N3.frac (70418268786892462209211566904331379080419027196836317114049420809071930382913874895661296314065606045650018371238166790948) (70403251635949556739105364176292412765115961955325417961645063197518620493286404874238435374202219366163228764016410435715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70403251635949556739105364176292412765115961955325417961645063197518620493286404874238435374202219366163228764016410435715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70403251635949556739105364176292412765115961955325417961645063197518620493286404874238435374202219366163228764016410435715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70418268786892462209211566904331379080419027196836317114049420809071930382913874895661296314065606045650018371238166790948 : Int) * 70403251635949556739105364176292412765115961955325417961645063197518620493286404874238435374202219366163228764016410435715 = (70418268786892462209211566904331379080419027196836317114049420809071930382913874895661296314065606045650018371238166790948 : Int) * 70403251635949556739105364176292412765115961955325417961645063197518620493286404874238435374202219366163228764016410435715 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082F01LogY ^ 2) * q11EdgeS001G035082F01LogH1)) = q11EdgeS001G035082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F01LogY ^ 2) 0 5 q11EdgeS001G035082F01LogH1 q11EdgeS001G035082F01LogH0 q11EdgeS001G035082F01LogH1_exact hBridge32
theorem q11EdgeS001G035082F01LogP0_exact : (q11EdgeS001G035082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G035082F01LogP0 := by
  have hBridge1 : q11EdgeS001G035082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G035082F01LogP1_exact : (q11EdgeS001G035082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G035082F01LogP1 := by
  have hBridge1 : q11EdgeS001G035082F01LogP1 = N3.frac (735621295016994469281) (1150018785804280681526689) := rfl
  have hBridge2 : q11EdgeS001G035082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082F01LogY = N3.frac (-27122339409) (1072389288367) := rfl
  have hInt4 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27122339409 : Int) * (-27122339409 : Int) * (1150018785804280681526689 : Int) = (735621295016994469281 : Int) * 1072389288367 * 1072389288367 := rfl
  have hBridge8 : (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) = N3.frac (735621295016994469281) (1150018785804280681526689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F01LogY ^ 2) = (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) := pow_two q11EdgeS001G035082F01LogY
  have hBridge10 : (q11EdgeS001G035082F01LogY ^ 2) = N3.frac (735621295016994469281) (1150018785804280681526689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (735621295016994469281 : Int) * (1150018785804280681526689 : Int) = (735621295016994469281 : Int) * 1 * 1150018785804280681526689 := rfl
  have hBridge15 : (q11EdgeS001G035082F01LogP0 * (q11EdgeS001G035082F01LogY ^ 2)) = N3.frac (735621295016994469281) (1150018785804280681526689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (735621295016994469281 : Int) * 1150018785804280681526689 = (735621295016994469281 : Int) * 1150018785804280681526689 := rfl
  have hBridge19 : (q11EdgeS001G035082F01LogP0 * (q11EdgeS001G035082F01LogY ^ 2)) = q11EdgeS001G035082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F01LogY ^ 2) 0 q11EdgeS001G035082F01LogP0 q11EdgeS001G035082F01LogP1 q11EdgeS001G035082F01LogP0_exact hBridge19
theorem q11EdgeS001G035082F01LogP2_exact : (q11EdgeS001G035082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G035082F01LogP2 := by
  have hBridge1 : q11EdgeS001G035082F01LogP2 = N3.frac (541138689682480012000942689776142852656961) (1322543207702752009983457072382765336467819302721) := rfl
  have hBridge2 : q11EdgeS001G035082F01LogP1 = N3.frac (735621295016994469281) (1150018785804280681526689) := rfl
  have hBridge3 : q11EdgeS001G035082F01LogY = N3.frac (-27122339409) (1072389288367) := rfl
  have hInt4 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27122339409 : Int) * (-27122339409 : Int) * (1150018785804280681526689 : Int) = (735621295016994469281 : Int) * 1072389288367 * 1072389288367 := rfl
  have hBridge8 : (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) = N3.frac (735621295016994469281) (1150018785804280681526689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F01LogY ^ 2) = (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) := pow_two q11EdgeS001G035082F01LogY
  have hBridge10 : (q11EdgeS001G035082F01LogY ^ 2) = N3.frac (735621295016994469281) (1150018785804280681526689) := hBridge9.trans hBridge8
  have hInt11 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1322543207702752009983457072382765336467819302721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (735621295016994469281 : Int) * (735621295016994469281 : Int) * (1322543207702752009983457072382765336467819302721 : Int) = (541138689682480012000942689776142852656961 : Int) * 1150018785804280681526689 * 1150018785804280681526689 := rfl
  have hBridge15 : (q11EdgeS001G035082F01LogP1 * (q11EdgeS001G035082F01LogY ^ 2)) = N3.frac (541138689682480012000942689776142852656961) (1322543207702752009983457072382765336467819302721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1322543207702752009983457072382765336467819302721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1322543207702752009983457072382765336467819302721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (541138689682480012000942689776142852656961 : Int) * 1322543207702752009983457072382765336467819302721 = (541138689682480012000942689776142852656961 : Int) * 1322543207702752009983457072382765336467819302721 := rfl
  have hBridge19 : (q11EdgeS001G035082F01LogP1 * (q11EdgeS001G035082F01LogY ^ 2)) = q11EdgeS001G035082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F01LogY ^ 2) 1 q11EdgeS001G035082F01LogP1 q11EdgeS001G035082F01LogP2 q11EdgeS001G035082F01LogP1_exact hBridge19
theorem q11EdgeS001G035082F01LogP3_exact : (q11EdgeS001G035082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G035082F01LogP3 := by
  have hBridge1 : q11EdgeS001G035082F01LogP3 = N3.frac (398073143688025450078318500881755997260950014060641432945315041) (1520949533896017460117145964166653253481291565588489749661290313731820769) := rfl
  have hBridge2 : q11EdgeS001G035082F01LogP2 = N3.frac (541138689682480012000942689776142852656961) (1322543207702752009983457072382765336467819302721) := rfl
  have hBridge3 : q11EdgeS001G035082F01LogY = N3.frac (-27122339409) (1072389288367) := rfl
  have hInt4 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27122339409 : Int) * (-27122339409 : Int) * (1150018785804280681526689 : Int) = (735621295016994469281 : Int) * 1072389288367 * 1072389288367 := rfl
  have hBridge8 : (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) = N3.frac (735621295016994469281) (1150018785804280681526689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F01LogY ^ 2) = (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) := pow_two q11EdgeS001G035082F01LogY
  have hBridge10 : (q11EdgeS001G035082F01LogY ^ 2) = N3.frac (735621295016994469281) (1150018785804280681526689) := hBridge9.trans hBridge8
  have hInt11 : (1322543207702752009983457072382765336467819302721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1520949533896017460117145964166653253481291565588489749661290313731820769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (541138689682480012000942689776142852656961 : Int) * (735621295016994469281 : Int) * (1520949533896017460117145964166653253481291565588489749661290313731820769 : Int) = (398073143688025450078318500881755997260950014060641432945315041 : Int) * 1322543207702752009983457072382765336467819302721 * 1150018785804280681526689 := rfl
  have hBridge15 : (q11EdgeS001G035082F01LogP2 * (q11EdgeS001G035082F01LogY ^ 2)) = N3.frac (398073143688025450078318500881755997260950014060641432945315041) (1520949533896017460117145964166653253481291565588489749661290313731820769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1520949533896017460117145964166653253481291565588489749661290313731820769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1520949533896017460117145964166653253481291565588489749661290313731820769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (398073143688025450078318500881755997260950014060641432945315041 : Int) * 1520949533896017460117145964166653253481291565588489749661290313731820769 = (398073143688025450078318500881755997260950014060641432945315041 : Int) * 1520949533896017460117145964166653253481291565588489749661290313731820769 := rfl
  have hBridge19 : (q11EdgeS001G035082F01LogP2 * (q11EdgeS001G035082F01LogY ^ 2)) = q11EdgeS001G035082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F01LogY ^ 2) 2 q11EdgeS001G035082F01LogP2 q11EdgeS001G035082F01LogP3 q11EdgeS001G035082F01LogP2_exact hBridge19
theorem q11EdgeS001G035082F01LogP4_exact : (q11EdgeS001G035082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G035082F01LogP4 := by
  have hBridge1 : q11EdgeS001G035082F01LogP4 = N3.frac (292831081471271399391567754599998171386485475982345994588718403546743072817141755521) (1749120536240684643512295054447656147972848913410592028444305923137475507229433458510362638003841) := rfl
  have hBridge2 : q11EdgeS001G035082F01LogP3 = N3.frac (398073143688025450078318500881755997260950014060641432945315041) (1520949533896017460117145964166653253481291565588489749661290313731820769) := rfl
  have hBridge3 : q11EdgeS001G035082F01LogY = N3.frac (-27122339409) (1072389288367) := rfl
  have hInt4 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27122339409 : Int) * (-27122339409 : Int) * (1150018785804280681526689 : Int) = (735621295016994469281 : Int) * 1072389288367 * 1072389288367 := rfl
  have hBridge8 : (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) = N3.frac (735621295016994469281) (1150018785804280681526689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F01LogY ^ 2) = (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) := pow_two q11EdgeS001G035082F01LogY
  have hBridge10 : (q11EdgeS001G035082F01LogY ^ 2) = N3.frac (735621295016994469281) (1150018785804280681526689) := hBridge9.trans hBridge8
  have hInt11 : (1520949533896017460117145964166653253481291565588489749661290313731820769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1749120536240684643512295054447656147972848913410592028444305923137475507229433458510362638003841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (398073143688025450078318500881755997260950014060641432945315041 : Int) * (735621295016994469281 : Int) * (1749120536240684643512295054447656147972848913410592028444305923137475507229433458510362638003841 : Int) = (292831081471271399391567754599998171386485475982345994588718403546743072817141755521 : Int) * 1520949533896017460117145964166653253481291565588489749661290313731820769 * 1150018785804280681526689 := rfl
  have hBridge15 : (q11EdgeS001G035082F01LogP3 * (q11EdgeS001G035082F01LogY ^ 2)) = N3.frac (292831081471271399391567754599998171386485475982345994588718403546743072817141755521) (1749120536240684643512295054447656147972848913410592028444305923137475507229433458510362638003841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1749120536240684643512295054447656147972848913410592028444305923137475507229433458510362638003841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1749120536240684643512295054447656147972848913410592028444305923137475507229433458510362638003841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (292831081471271399391567754599998171386485475982345994588718403546743072817141755521 : Int) * 1749120536240684643512295054447656147972848913410592028444305923137475507229433458510362638003841 = (292831081471271399391567754599998171386485475982345994588718403546743072817141755521 : Int) * 1749120536240684643512295054447656147972848913410592028444305923137475507229433458510362638003841 := rfl
  have hBridge19 : (q11EdgeS001G035082F01LogP3 * (q11EdgeS001G035082F01LogY ^ 2)) = q11EdgeS001G035082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F01LogY ^ 2) 3 q11EdgeS001G035082F01LogP3 q11EdgeS001G035082F01LogP4 q11EdgeS001G035082F01LogP3_exact hBridge19
theorem q11EdgeS001G035082F01LogP5_exact : (q11EdgeS001G035082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G035082F01LogP5 := by
  have hBridge1 : q11EdgeS001G035082F01LogP5 = N3.frac (215412779373123680935472813800066742128938206707108558277550666710739099396259602993521881389424046650401) (2011521475312844478260153262179783221860456055866440513189858948500532014093897282121098153548634839033235107543326012449) := rfl
  have hBridge2 : q11EdgeS001G035082F01LogP4 = N3.frac (292831081471271399391567754599998171386485475982345994588718403546743072817141755521) (1749120536240684643512295054447656147972848913410592028444305923137475507229433458510362638003841) := rfl
  have hBridge3 : q11EdgeS001G035082F01LogY = N3.frac (-27122339409) (1072389288367) := rfl
  have hInt4 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27122339409 : Int) * (-27122339409 : Int) * (1150018785804280681526689 : Int) = (735621295016994469281 : Int) * 1072389288367 * 1072389288367 := rfl
  have hBridge8 : (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) = N3.frac (735621295016994469281) (1150018785804280681526689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F01LogY ^ 2) = (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) := pow_two q11EdgeS001G035082F01LogY
  have hBridge10 : (q11EdgeS001G035082F01LogY ^ 2) = N3.frac (735621295016994469281) (1150018785804280681526689) := hBridge9.trans hBridge8
  have hInt11 : (1749120536240684643512295054447656147972848913410592028444305923137475507229433458510362638003841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2011521475312844478260153262179783221860456055866440513189858948500532014093897282121098153548634839033235107543326012449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (292831081471271399391567754599998171386485475982345994588718403546743072817141755521 : Int) * (735621295016994469281 : Int) * (2011521475312844478260153262179783221860456055866440513189858948500532014093897282121098153548634839033235107543326012449 : Int) = (215412779373123680935472813800066742128938206707108558277550666710739099396259602993521881389424046650401 : Int) * 1749120536240684643512295054447656147972848913410592028444305923137475507229433458510362638003841 * 1150018785804280681526689 := rfl
  have hBridge15 : (q11EdgeS001G035082F01LogP4 * (q11EdgeS001G035082F01LogY ^ 2)) = N3.frac (215412779373123680935472813800066742128938206707108558277550666710739099396259602993521881389424046650401) (2011521475312844478260153262179783221860456055866440513189858948500532014093897282121098153548634839033235107543326012449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2011521475312844478260153262179783221860456055866440513189858948500532014093897282121098153548634839033235107543326012449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2011521475312844478260153262179783221860456055866440513189858948500532014093897282121098153548634839033235107543326012449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (215412779373123680935472813800066742128938206707108558277550666710739099396259602993521881389424046650401 : Int) * 2011521475312844478260153262179783221860456055866440513189858948500532014093897282121098153548634839033235107543326012449 = (215412779373123680935472813800066742128938206707108558277550666710739099396259602993521881389424046650401 : Int) * 2011521475312844478260153262179783221860456055866440513189858948500532014093897282121098153548634839033235107543326012449 := rfl
  have hBridge19 : (q11EdgeS001G035082F01LogP4 * (q11EdgeS001G035082F01LogY ^ 2)) = q11EdgeS001G035082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F01LogY ^ 2) 4 q11EdgeS001G035082F01LogP4 q11EdgeS001G035082F01LogP5 q11EdgeS001G035082F01LogP4_exact hBridge19
theorem q11EdgeS001G035082F01LogP6_exact : (q11EdgeS001G035082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G035082F01LogP6 := by
  have hBridge1 : q11EdgeS001G035082F01LogP6 = N3.frac (158462227725667356226710703557570506008656447717720872240745975431847319782346932247775782467899179756382288448377950740831681) (2313287484658512764852885847818993258648036568527925570174674622878528323547272065184245531389251089020689273348672764359123902319383031939751361) := rfl
  have hBridge2 : q11EdgeS001G035082F01LogP5 = N3.frac (215412779373123680935472813800066742128938206707108558277550666710739099396259602993521881389424046650401) (2011521475312844478260153262179783221860456055866440513189858948500532014093897282121098153548634839033235107543326012449) := rfl
  have hBridge3 : q11EdgeS001G035082F01LogY = N3.frac (-27122339409) (1072389288367) := rfl
  have hInt4 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27122339409 : Int) * (-27122339409 : Int) * (1150018785804280681526689 : Int) = (735621295016994469281 : Int) * 1072389288367 * 1072389288367 := rfl
  have hBridge8 : (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) = N3.frac (735621295016994469281) (1150018785804280681526689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F01LogY ^ 2) = (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) := pow_two q11EdgeS001G035082F01LogY
  have hBridge10 : (q11EdgeS001G035082F01LogY ^ 2) = N3.frac (735621295016994469281) (1150018785804280681526689) := hBridge9.trans hBridge8
  have hInt11 : (2011521475312844478260153262179783221860456055866440513189858948500532014093897282121098153548634839033235107543326012449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2313287484658512764852885847818993258648036568527925570174674622878528323547272065184245531389251089020689273348672764359123902319383031939751361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (215412779373123680935472813800066742128938206707108558277550666710739099396259602993521881389424046650401 : Int) * (735621295016994469281 : Int) * (2313287484658512764852885847818993258648036568527925570174674622878528323547272065184245531389251089020689273348672764359123902319383031939751361 : Int) = (158462227725667356226710703557570506008656447717720872240745975431847319782346932247775782467899179756382288448377950740831681 : Int) * 2011521475312844478260153262179783221860456055866440513189858948500532014093897282121098153548634839033235107543326012449 * 1150018785804280681526689 := rfl
  have hBridge15 : (q11EdgeS001G035082F01LogP5 * (q11EdgeS001G035082F01LogY ^ 2)) = N3.frac (158462227725667356226710703557570506008656447717720872240745975431847319782346932247775782467899179756382288448377950740831681) (2313287484658512764852885847818993258648036568527925570174674622878528323547272065184245531389251089020689273348672764359123902319383031939751361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2313287484658512764852885847818993258648036568527925570174674622878528323547272065184245531389251089020689273348672764359123902319383031939751361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2313287484658512764852885847818993258648036568527925570174674622878528323547272065184245531389251089020689273348672764359123902319383031939751361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (158462227725667356226710703557570506008656447717720872240745975431847319782346932247775782467899179756382288448377950740831681 : Int) * 2313287484658512764852885847818993258648036568527925570174674622878528323547272065184245531389251089020689273348672764359123902319383031939751361 = (158462227725667356226710703557570506008656447717720872240745975431847319782346932247775782467899179756382288448377950740831681 : Int) * 2313287484658512764852885847818993258648036568527925570174674622878528323547272065184245531389251089020689273348672764359123902319383031939751361 := rfl
  have hBridge19 : (q11EdgeS001G035082F01LogP5 * (q11EdgeS001G035082F01LogY ^ 2)) = q11EdgeS001G035082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F01LogY ^ 2) 5 q11EdgeS001G035082F01LogP5 q11EdgeS001G035082F01LogP6 q11EdgeS001G035082F01LogP5_exact hBridge19
def q11EdgeS001G035082F01LogPositive : QI := ⟨((1496432533805 : Rat) / 549755813888), ((748216266903 : Rat) / 274877906944)⟩
theorem q11EdgeS001G035082F01LogPositive_exact : logPos q11EdgeS001G035082F01LogArgument q11EdgeS001G035082F01LogK = q11EdgeS001G035082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G035082F01LogArgument q11EdgeS001G035082F01LogK q11EdgeS001G035082F01LogDown q11EdgeS001G035082F01LogUp q11EdgeS001G035082F01LogY q11EdgeS001G035082F01LogH0 q11EdgeS001G035082F01LogP6 q11EdgeS001G035082F01LogPositive
    q11EdgeS001G035082F01LogDown_exact q11EdgeS001G035082F01LogUp_exact q11EdgeS001G035082F01LogY_exact q11EdgeS001G035082F01LogH0_exact q11EdgeS001G035082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F01LogDown = N3.frac (522633474479) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G035082F01LogUp = N3.frac (1045266948959) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G035082F01LogY = N3.frac (-27122339409) (1072389288367) := rfl
  have hBridge7 : q11EdgeS001G035082F01LogH0 = N3.frac (70418268786892462209211566904331379080419027196836317114049420809071930382913874895661296314065606045650018371238166790948) (70403251635949556739105364176292412765115961955325417961645063197518620493286404874238435374202219366163228764016410435715) := rfl
  have hBridge8 : q11EdgeS001G035082F01LogP6 = N3.frac (158462227725667356226710703557570506008656447717720872240745975431847319782346932247775782467899179756382288448377950740831681) (2313287484658512764852885847818993258648036568527925570174674622878528323547272065184245531389251089020689273348672764359123902319383031939751361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (522633474479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522633474478 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G035082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1072389288367 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1072389288366 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-27122339409 : Int) * 1 < (0 : Int) * 1072389288367 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27122339408 rfl
  have hBridge16 : q11EdgeS001G035082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G035082F01LogY) = N3.frac (27122339409) (1072389288367) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-27122339409) (1072389288367))
  have hInt18 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (70403251635949556739105364176292412765115961955325417961645063197518620493286404874238435374202219366163228764016410435715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (75499692920598773705758290569246595657684133163504070813795389023025734991026950224200395842020237376431810693406583363866201250827405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-27122339409 : Int) * (70418268786892462209211566904331379080419027196836317114049420809071930382913874895661296314065606045650018371238166790948 : Int) * (75499692920598773705758290569246595657684133163504070813795389023025734991026950224200395842020237376431810693406583363866201250827405 : Int) = (-1909908186632288050421942083867987095628167161574196443784803753583516282140209449335490140135008027863402146291806923279044004869732 : Int) * 1072389288367 * 70403251635949556739105364176292412765115961955325417961645063197518620493286404874238435374202219366163228764016410435715 := rfl
  have hBridge22 : (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogH0) = N3.frac (-1909908186632288050421942083867987095628167161574196443784803753583516282140209449335490140135008027863402146291806923279044004869732) (75499692920598773705758290569246595657684133163504070813795389023025734991026950224200395842020237376431810693406583363866201250827405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (75499692920598773705758290569246595657684133163504070813795389023025734991026950224200395842020237376431810693406583363866201250827405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75499692920598773705758290569246595657684133163504070813795389023025734991026950224200395842020237376431810693406583363866201250827405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1909908186632288050421942083867987095628167161574196443784803753583516282140209449335490140135008027863402146291806923279044004869732 : Int) * (75499692920598773705758290569246595657684133163504070813795389023025734991026950224200395842020237376431810693406583363866201250827405 : Int) = (-3819816373264576100843884167735974191256334323148392887569607507167032564280418898670980280270016055726804292583613846558088009739464 : Int) * 1 * 75499692920598773705758290569246595657684133163504070813795389023025734991026950224200395842020237376431810693406583363866201250827405 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogH0)) = N3.frac (-3819816373264576100843884167735974191256334323148392887569607507167032564280418898670980280270016055726804292583613846558088009739464) (75499692920598773705758290569246595657684133163504070813795389023025734991026950224200395842020237376431810693406583363866201250827405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2313287484658512764852885847818993258648036568527925570174674622878528323547272065184245531389251089020689273348672764359123902319383031939751361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2480744719461229933909171863788895639667938304245454730966362038714479085973112619067071502146318736227976736786213524835035562431863190372364793641709717487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27122339409 : Int) * (158462227725667356226710703557570506008656447717720872240745975431847319782346932247775782467899179756382288448377950740831681 : Int) * (2480744719461229933909171863788895639667938304245454730966362038714479085973112619067071502146318736227976736786213524835035562431863190372364793641709717487 : Int) = (4297866323881800176612557253541611035414654067076288920837038705013338355003773503014102057424913200545302361253046755504719847022016529 : Int) * 1072389288367 * 2313287484658512764852885847818993258648036568527925570174674622878528323547272065184245531389251089020689273348672764359123902319383031939751361 := rfl
  have hBridge32 : ((-q11EdgeS001G035082F01LogY) * q11EdgeS001G035082F01LogP6) = N3.frac (4297866323881800176612557253541611035414654067076288920837038705013338355003773503014102057424913200545302361253046755504719847022016529) (2480744719461229933909171863788895639667938304245454730966362038714479085973112619067071502146318736227976736786213524835035562431863190372364793641709717487) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1072389288367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-27122339409 : Int) * (-27122339409 : Int) * (1150018785804280681526689 : Int) = (735621295016994469281 : Int) * 1072389288367 * 1072389288367 := rfl
  have hBridge37 : (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) = N3.frac (735621295016994469281) (1150018785804280681526689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G035082F01LogY ^ 2) = (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogY) := pow_two q11EdgeS001G035082F01LogY
  have hBridge39 : (q11EdgeS001G035082F01LogY ^ 2) = N3.frac (735621295016994469281) (1150018785804280681526689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1150018785804280681526689 - (735621295016994469281 : Int) * 1) * (1150018785804280681526689 : Int) = (1149283164509263687057408 : Int) * 1 * 1150018785804280681526689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G035082F01LogY ^ 2)) = N3.frac (1149283164509263687057408) (1150018785804280681526689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2480744719461229933909171863788895639667938304245454730966362038714479085973112619067071502146318736227976736786213524835035562431863190372364793641709717487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1150018785804280681526689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2479157885693240325929145980597541232591540101045114512329148777251053072533049838668248522436460226738691496097226304913439190527260771364075055781420990464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1149283164509263687057408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4297866323881800176612557253541611035414654067076288920837038705013338355003773503014102057424913200545302361253046755504719847022016529 : Int) * 1150018785804280681526689 * (2479157885693240325929145980597541232591540101045114512329148777251053072533049838668248522436460226738691496097226304913439190527260771364075055781420990464 : Int) = (4297866323881800176612557253541611035414654067076288920837038705013338355003773503014102057424913200545302361253046755504719847022016529 : Int) * 2480744719461229933909171863788895639667938304245454730966362038714479085973112619067071502146318736227976736786213524835035562431863190372364793641709717487 * (1149283164509263687057408 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G035082F01LogY) * q11EdgeS001G035082F01LogP6) / ((1 : Rat) - (q11EdgeS001G035082F01LogY ^ 2))) = N3.frac (4297866323881800176612557253541611035414654067076288920837038705013338355003773503014102057424913200545302361253046755504719847022016529) (2479157885693240325929145980597541232591540101045114512329148777251053072533049838668248522436460226738691496097226304913439190527260771364075055781420990464) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2479157885693240325929145980597541232591540101045114512329148777251053072533049838668248522436460226738691496097226304913439190527260771364075055781420990464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1239578942846620162964572990298770616295770050522557256164574388625526536266524919334124261218230113369345748048613152456719595263630385682037527890710495232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4297866323881800176612557253541611035414654067076288920837038705013338355003773503014102057424913200545302361253046755504719847022016529 : Int) * (1239578942846620162964572990298770616295770050522557256164574388625526536266524919334124261218230113369345748048613152456719595263630385682037527890710495232 : Int) = (4297866323881800176612557253541611035414654067076288920837038705013338355003773503014102057424913200545302361253046755504719847022016529 : Int) * 1 * 2479157885693240325929145980597541232591540101045114512329148777251053072533049838668248522436460226738691496097226304913439190527260771364075055781420990464 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G035082F01LogY) * q11EdgeS001G035082F01LogP6) / ((1 : Rat) - (q11EdgeS001G035082F01LogY ^ 2)))) = N3.frac (4297866323881800176612557253541611035414654067076288920837038705013338355003773503014102057424913200545302361253046755504719847022016529) (1239578942846620162964572990298770616295770050522557256164574388625526536266524919334124261218230113369345748048613152456719595263630385682037527890710495232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G035082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G035082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G035082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G035082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1045266948959 : Int) * 549755813888 - (522633474479 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G035082F01LogUp - q11EdgeS001G035082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1045266948958 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (522633474479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1045266948958 : Int) = (1 : Int) * 1099511627776 * (522633474479 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G035082F01LogUp - q11EdgeS001G035082F01LogDown) / q11EdgeS001G035082F01LogDown) = N3.frac (1) (1045266948958) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (75499692920598773705758290569246595657684133163504070813795389023025734991026950224200395842020237376431810693406583363866201250827405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1239578942846620162964572990298770616295770050522557256164574388625526536266524919334124261218230113369345748048613152456719595263630385682037527890710495232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (43385262999631705703760054660456971570351951768289503965760103601893428769328372176694349142638053967927101181701460335985185834227063498871313476174867333120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3819816373264576100843884167735974191256334323148392887569607507167032564280418898670980280270016055726804292583613846558088009739464 : Int) * 1239578942846620162964572990298770616295770050522557256164574388625526536266524919334124261218230113369345748048613152456719595263630385682037527890710495232 - (4297866323881800176612557253541611035414654067076288920837038705013338355003773503014102057424913200545302361253046755504719847022016529 : Int) * 75499692920598773705758290569246595657684133163504070813795389023025734991026950224200395842020237376431810693406583363866201250827405) * (43385262999631705703760054660456971570351951768289503965760103601893428769328372176694349142638053967927101181701460335985185834227063498871313476174867333120 : Int) = (-2195025324654905400364233589490523097485847207587563488851482110820998906779091940383434466016234038818497234513696140330191693511305768841522225899216153171 : Int) * 75499692920598773705758290569246595657684133163504070813795389023025734991026950224200395842020237376431810693406583363866201250827405 * 1239578942846620162964572990298770616295770050522557256164574388625526536266524919334124261218230113369345748048613152456719595263630385682037527890710495232 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082F01LogY) * q11EdgeS001G035082F01LogP6) / ((1 : Rat) - (q11EdgeS001G035082F01LogY ^ 2))))) = N3.frac (-2195025324654905400364233589490523097485847207587563488851482110820998906779091940383434466016234038818497234513696140330191693511305768841522225899216153171) (43385262999631705703760054660456971570351951768289503965760103601893428769328372176694349142638053967927101181701460335985185834227063498871313476174867333120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G035082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (43385262999631705703760054660456971570351951768289503965760103601893428769328372176694349142638053967927101181701460335985185834227063498871313476174867333120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4137541103327913828254704919858643681559748818234396359039316520871489407475316255254206575645261189263067358179231675718802054808336591612941119782912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2195025324654905400364233589490523097485847207587563488851482110820998906779091940383434466016234038818497234513696140330191693511305768841522225899216153171 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 43385262999631705703760054660456971570351951768289503965760103601893428769328372176694349142638053967927101181701460335985185834227063498871313476174867333120) * (4137541103327913828254704919858643681559748818234396359039316520871489407475316255254206575645261189263067358179231675718802054808336591612941119782912000000000000000000000 : Int) = (11262365873292047886477217061807397509816199109788699433035769816358952663517856919277540623247900957398128554440420556631136591242442231440628777443926504217314357010957341 : Int) * 43385262999631705703760054660456971570351951768289503965760103601893428769328372176694349142638053967927101181701460335985185834227063498871313476174867333120 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082F01LogY) * q11EdgeS001G035082F01LogP6) / ((1 : Rat) - (q11EdgeS001G035082F01LogY ^ 2))))) + ((q11EdgeS001G035082F01LogK : Rat) * L2.lo)) = N3.frac (11262365873292047886477217061807397509816199109788699433035769816358952663517856919277540623247900957398128554440420556631136591242442231440628777443926504217314357010957341) (4137541103327913828254704919858643681559748818234396359039316520871489407475316255254206575645261189263067358179231675718802054808336591612941119782912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (75499692920598773705758290569246595657684133163504070813795389023025734991026950224200395842020237376431810693406583363866201250827405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1239578942846620162964572990298770616295770050522557256164574388625526536266524919334124261218230113369345748048613152456719595263630385682037527890710495232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (43385262999631705703760054660456971570351951768289503965760103601893428769328372176694349142638053967927101181701460335985185834227063498871313476174867333120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3819816373264576100843884167735974191256334323148392887569607507167032564280418898670980280270016055726804292583613846558088009739464 : Int) * 1239578942846620162964572990298770616295770050522557256164574388625526536266524919334124261218230113369345748048613152456719595263630385682037527890710495232 + (4297866323881800176612557253541611035414654067076288920837038705013338355003773503014102057424913200545302361253046755504719847022016529 : Int) * 75499692920598773705758290569246595657684133163504070813795389023025734991026950224200395842020237376431810693406583363866201250827405) * (43385262999631705703760054660456971570351951768289503965760103601893428769328372176694349142638053967927101181701460335985185834227063498871313476174867333120 : Int) = (-2195025324654905400063382946818797085122968199839650716372456326125658682320499231032500781165969893607510090493952216292020528223592495956191836607674996141 : Int) * 75499692920598773705758290569246595657684133163504070813795389023025734991026950224200395842020237376431810693406583363866201250827405 * 1239578942846620162964572990298770616295770050522557256164574388625526536266524919334124261218230113369345748048613152456719595263630385682037527890710495232 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082F01LogY) * q11EdgeS001G035082F01LogP6) / ((1 : Rat) - (q11EdgeS001G035082F01LogY ^ 2))))) = N3.frac (-2195025324654905400063382946818797085122968199839650716372456326125658682320499231032500781165969893607510090493952216292020528223592495956191836607674996141) (43385262999631705703760054660456971570351951768289503965760103601893428769328372176694349142638053967927101181701460335985185834227063498871313476174867333120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (43385262999631705703760054660456971570351951768289503965760103601893428769328372176694349142638053967927101181701460335985185834227063498871313476174867333120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1045266948958 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (43385262999631705703760054660456971570351951768289503965760103601893428769328372176694349142638053967927101181701460335985185834227063498871313476174867333120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2195025324654905400063382946818797085122968199839650716372456326125658682320499231032500781165969893607510090493952216292020528223592495956191836607674996141 : Int) * 1045266948958 + (1 : Int) * 43385262999631705703760054660456971570351951768289503965760103601893428769328372176694349142638053967927101181701460335985185834227063498871313476174867333120) * (43385262999631705703760054660456971570351951768289503965760103601893428769328372176694349142638053967927101181701460335985185834227063498871313476174867333120 : Int) = (-2195025324613399004933525096219893202258868442820887329103930373497419411729844136920139359768522140917368483824904988374933250351092911637208412938484995501 : Int) * 43385262999631705703760054660456971570351951768289503965760103601893428769328372176694349142638053967927101181701460335985185834227063498871313476174867333120 * 1045266948958 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082F01LogY) * q11EdgeS001G035082F01LogP6) / ((1 : Rat) - (q11EdgeS001G035082F01LogY ^ 2))))) + ((q11EdgeS001G035082F01LogUp - q11EdgeS001G035082F01LogDown) / q11EdgeS001G035082F01LogDown)) = N3.frac (-2195025324613399004933525096219893202258868442820887329103930373497419411729844136920139359768522140917368483824904988374933250351092911637208412938484995501) (43385262999631705703760054660456971570351951768289503965760103601893428769328372176694349142638053967927101181701460335985185834227063498871313476174867333120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G035082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (43385262999631705703760054660456971570351951768289503965760103601893428769328372176694349142638053967927101181701460335985185834227063498871313476174867333120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4137541103327913828254704919858643681559748818234396359039316520871489407475316255254206575645261189263067358179231675718802054808336591612941119782912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2195025324613399004933525096219893202258868442820887329103930373497419411729844136920139359768522140917368483824904988374933250351092911637208412938484995501 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 43385262999631705703760054660456971570351951768289503965760103601893428769328372176694349142638053967927101181701460335985185834227063498871313476174867333120) * (4137541103327913828254704919858643681559748818234396359039316520871489407475316255254206575645261189263067358179231675718802054808336591612941119782912000000000000000000000 : Int) = (11262365873296006244822654068306607554490311332785268498704730344198302172844056280875638312049191983190050756289341699955699317061745619897760597769552821400378365142432739 : Int) * 43385262999631705703760054660456971570351951768289503965760103601893428769328372176694349142638053967927101181701460335985185834227063498871313476174867333120 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082F01LogY) * q11EdgeS001G035082F01LogP6) / ((1 : Rat) - (q11EdgeS001G035082F01LogY ^ 2))))) + ((q11EdgeS001G035082F01LogUp - q11EdgeS001G035082F01LogDown) / q11EdgeS001G035082F01LogDown)) + ((q11EdgeS001G035082F01LogK : Rat) * L2.hi)) = N3.frac (11262365873296006244822654068306607554490311332785268498704730344198302172844056280875638312049191983190050756289341699955699317061745619897760597769552821400378365142432739) (4137541103327913828254704919858643681559748818234396359039316520871489407475316255254206575645261189263067358179231675718802054808336591612941119782912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4137541103327913828254704919858643681559748818234396359039316520871489407475316255254206575645261189263067358179231675718802054808336591612941119782912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2992865067610 : Int) * 4137541103327913828254704919858643681559748818234396359039316520871489407475316255254206575645261189263067358179231675718802054808336591612941119782912000000000000000000000 ≤ (11262365873292047886477217061807397509816199109788699433035769816358952663517856919277540623247900957398128554440420556631136591242442231440628777443926504217314357010957341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1560519897334021692992382962081064637390789103425706131840514950038448070400343829803921064126061575822343383506877129814385299629489178286431814208317520212503871006703616 rfl
  have hInt115 : (11262365873292047886477217061807397509816199109788699433035769816358952663517856919277540623247900957398128554440420556631136591242442231440628777443926504217314357010957341 : Int) * 1099511627776 < ((2992865067610 : Int)+1) * 4137541103327913828254704919858643681559748818234396359039316520871489407475316255254206575645261189263067358179231675718802054808336591612941119782912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2577021205993892135262321957777579044168959714808690227198801570833041337074972425450285511519199613440723974672354545904416755178847413326509305574594479787496128993296383 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082F01LogY) * q11EdgeS001G035082F01LogP6) / ((1 : Rat) - (q11EdgeS001G035082F01LogY ^ 2))))) + ((q11EdgeS001G035082F01LogK : Rat) * L2.lo))) = N3.frac (2992865067610) 1099511627776 := root129_rdn_cert (2992865067610 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4137541103327913828254704919858643681559748818234396359039316520871489407475316255254206575645261189263067358179231675718802054808336591612941119782912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2992865067612 : Int)-1) * 4137541103327913828254704919858643681559748818234396359039316520871489407475316255254206575645261189263067358179231675718802054808336591612941119782912000000000000000000000 < (11262365873296006244822654068306607554490311332785268498704730344198302172844056280875638312049191983190050756289341699955699317061745619897760597769552821400378365142432739 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1775239821718264982752805519985230710486594142077538095336541653403311697141442093520696467257980013420599151580604403093435129714609549108845067080192080049918946484158463 rfl
  have hInt119 : (11262365873296006244822654068306607554490311332785268498704730344198302172844056280875638312049191983190050756289341699955699317061745619897760597769552821400378365142432739 : Int) * 1099511627776 ≤ (2992865067612 : Int) * 4137541103327913828254704919858643681559748818234396359039316520871489407475316255254206575645261189263067358179231675718802054808336591612941119782912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2362301281609648845501899399873412971073154676156858263702774867468177710333874161733510108387281175842468206598627272625366925093727042504096052702719919950081053515841536 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082F01LogY) * q11EdgeS001G035082F01LogP6) / ((1 : Rat) - (q11EdgeS001G035082F01LogY ^ 2))))) + ((q11EdgeS001G035082F01LogUp - q11EdgeS001G035082F01LogDown) / q11EdgeS001G035082F01LogDown)) + ((q11EdgeS001G035082F01LogK : Rat) * L2.hi))) = N3.frac (2992865067612) 1099511627776 := root129_rup_cert (2992865067612 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G035082F01LogPositive.lo = N3.frac (1496432533805) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G035082F01LogPositive.hi = N3.frac (748216266903) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2992865067610 : Int) * 549755813888 = (1496432533805 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082F01LogY) * q11EdgeS001G035082F01LogP6) / ((1 : Rat) - (q11EdgeS001G035082F01LogY ^ 2))))) + ((q11EdgeS001G035082F01LogK : Rat) * L2.lo))) = q11EdgeS001G035082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2992865067612 : Int) * 274877906944 = (748216266903 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G035082F01LogY * q11EdgeS001G035082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082F01LogY) * q11EdgeS001G035082F01LogP6) / ((1 : Rat) - (q11EdgeS001G035082F01LogY ^ 2))))) + ((q11EdgeS001G035082F01LogUp - q11EdgeS001G035082F01LogDown) / q11EdgeS001G035082F01LogDown)) + ((q11EdgeS001G035082F01LogK : Rat) * L2.hi))) = q11EdgeS001G035082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G035082F01LogValue : QI := ⟨((1496432533805 : Rat) / 549755813888), ((748216266903 : Rat) / 274877906944)⟩
theorem q11EdgeS001G035082F01LogValue_exact : logI q11EdgeS001G035082F01LogArgument = q11EdgeS001G035082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G035082F01LogArgument q11EdgeS001G035082F01LogK q11EdgeS001G035082F01LogPositive q11EdgeS001G035082F01LogValue q11EdgeS001G035082F01LogK_exact q11EdgeS001G035082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F01LogArgument = N3.frac (382826207262066894419177185917162249786961241) (25168323431725661139517896296541306025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25168323431725661139517896296541306025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25168323431725661139517896296541306024999999 rfl
  have hInt7 : (0 : Int) * 25168323431725661139517896296541306025000000 < (382826207262066894419177185917162249786961241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382826207262066894419177185917162249786961240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G035082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082F01LogPositive.lo = N3.frac (1496432533805) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G035082F01LogPositive.hi = N3.frac (748216266903) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G035082F01LogValue.lo = N3.frac (1496432533805) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G035082F01LogValue.hi = N3.frac (748216266903) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1496432533805 : Int) * 549755813888 = (1496432533805 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G035082F01LogPositive.lo = q11EdgeS001G035082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (748216266903 : Int) * 274877906944 = (748216266903 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G035082F01LogPositive.hi = q11EdgeS001G035082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G035082F01AtanMagnitude : Rat := ((19554682181437624353829 : Rat) / 663786144050000000000)
def q11EdgeS001G035082F01AtanReduced : Rat := ((663786144050000000000 : Rat) / 19554682181437624353829)
def q11EdgeS001G035082F01AtanRatio : Rat := ((663786144050000000000 : Rat) / 19554682181437624353829)
def q11EdgeS001G035082F01AtanDown : Rat := ((18661530189 : Rat) / 549755813888)
def q11EdgeS001G035082F01AtanUp : Rat := ((37323060379 : Rat) / 1099511627776)
def q11EdgeS001G035082F01AtanIndex : Nat := 0
theorem q11EdgeS001G035082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G035082F01AtanArgument = q11EdgeS001G035082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G035082F01AtanArgument = N3.frac (19554682181437624353829) (663786144050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt5 : (0 : Int) * 663786144050000000000 ≤ (19554682181437624353829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19554682181437624353829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G035082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G035082F01AtanMagnitude = N3.frac (19554682181437624353829) (663786144050000000000) := rfl
  have hInt8 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19554682181437624353829 : Int) * 663786144050000000000 = (19554682181437624353829 : Int) * 663786144050000000000 := rfl
  have hBridge11 : q11EdgeS001G035082F01AtanArgument = q11EdgeS001G035082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G035082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G035082F01AtanMagnitude = q11EdgeS001G035082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G035082F01AtanMagnitude = N3.frac (19554682181437624353829) (663786144050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt5 : (1 : Int) * 663786144050000000000 < (19554682181437624353829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18890896037387624353828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G035082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19554682181437624353829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19554682181437624353829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 663786144050000000000 * (19554682181437624353829 : Int) = (663786144050000000000 : Int) * 1 * (19554682181437624353829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G035082F01AtanMagnitude) = N3.frac (663786144050000000000) (19554682181437624353829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G035082F01AtanReduced = N3.frac (663786144050000000000) (19554682181437624353829) := rfl
  have hInt14 : (19554682181437624353829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19554682181437624353829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (663786144050000000000 : Int) * 19554682181437624353829 = (663786144050000000000 : Int) * 19554682181437624353829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G035082F01AtanMagnitude) = q11EdgeS001G035082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G035082F01AtanIndex_exact : atIdx q11EdgeS001G035082F01AtanReduced = q11EdgeS001G035082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G035082F01AtanReduced = N3.frac (663786144050000000000) (19554682181437624353829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19554682181437624353829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19554682181437624353828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (663786144050000000000 : Int) * 8 < (1 : Int) * 19554682181437624353829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14244393029037624353828 rfl
  have hBridge13 : q11EdgeS001G035082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G035082F01AtanIndex]
theorem q11EdgeS001G035082F01AtanRatio_exact : (q11EdgeS001G035082F01AtanReduced - (q11EdgeS001G035082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G035082F01AtanReduced * ((q11EdgeS001G035082F01AtanIndex : Rat) / 4)) = q11EdgeS001G035082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G035082F01AtanReduced = N3.frac (663786144050000000000) (19554682181437624353829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G035082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G035082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G035082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G035082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19554682181437624353829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19554682181437624353829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((663786144050000000000 : Int) * 1 - (0 : Int) * 19554682181437624353829) * (19554682181437624353829 : Int) = (663786144050000000000 : Int) * 19554682181437624353829 * 1 := rfl
  have hBridge16 : (q11EdgeS001G035082F01AtanReduced - ((q11EdgeS001G035082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (663786144050000000000) (19554682181437624353829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19554682181437624353829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (663786144050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19554682181437624353829 * 1 := rfl
  have hBridge22 : (q11EdgeS001G035082F01AtanReduced * ((q11EdgeS001G035082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G035082F01AtanReduced * ((q11EdgeS001G035082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19554682181437624353829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19554682181437624353829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (663786144050000000000 : Int) * 1 * (19554682181437624353829 : Int) = (663786144050000000000 : Int) * 19554682181437624353829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082F01AtanReduced - ((q11EdgeS001G035082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082F01AtanReduced * ((q11EdgeS001G035082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (663786144050000000000) (19554682181437624353829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G035082F01AtanRatio = N3.frac (663786144050000000000) (19554682181437624353829) := rfl
  have hInt35 : (19554682181437624353829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19554682181437624353829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (663786144050000000000 : Int) * 19554682181437624353829 = (663786144050000000000 : Int) * 19554682181437624353829 := rfl
  have hBridge38 : ((q11EdgeS001G035082F01AtanReduced - ((q11EdgeS001G035082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082F01AtanReduced * ((q11EdgeS001G035082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G035082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G035082F01AtanDown_exact : rdn q11EdgeS001G035082F01AtanRatio = q11EdgeS001G035082F01AtanDown := by
  have hBridge1 : q11EdgeS001G035082F01AtanRatio = N3.frac (663786144050000000000) (19554682181437624353829) := rfl
  have hInt2 : 0 < (19554682181437624353829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (37323060378 : Int) * 19554682181437624353829 ≤ (663786144050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9172712533956997512638 rfl
  have hInt4 : (663786144050000000000 : Int) * 1099511627776 < ((37323060378 : Int)+1) * 19554682181437624353829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10381969647480626841190 rfl
  have hBridge5 : (rdn q11EdgeS001G035082F01AtanRatio) = N3.frac (37323060378) 1099511627776 := root129_rdn_cert (37323060378 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082F01AtanDown = N3.frac (18661530189) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37323060378 : Int) * 549755813888 = (18661530189 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G035082F01AtanRatio) = q11EdgeS001G035082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G035082F01AtanUp_exact : rup q11EdgeS001G035082F01AtanRatio = q11EdgeS001G035082F01AtanUp := by
  have hBridge1 : q11EdgeS001G035082F01AtanRatio = N3.frac (663786144050000000000) (19554682181437624353829) := rfl
  have hInt2 : 0 < (19554682181437624353829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((37323060379 : Int)-1) * 19554682181437624353829 < (663786144050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9172712533956997512637 rfl
  have hInt4 : (663786144050000000000 : Int) * 1099511627776 ≤ (37323060379 : Int) * 19554682181437624353829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10381969647480626841191 rfl
  have hBridge5 : (rup q11EdgeS001G035082F01AtanRatio) = N3.frac (37323060379) 1099511627776 := root129_rup_cert (37323060379 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082F01AtanUp = N3.frac (37323060379) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37323060379 : Int) * 1099511627776 = (37323060379 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G035082F01AtanRatio) = q11EdgeS001G035082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G035082F01AtanH0 : Rat := ((970492790068754324956085829952618867617334934327645587663351525759743431525839559770092792337297326489489020499548776453 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G035082F01AtanH1 : Rat := ((3210105197582576874402521177334764979174897116159466243725408639573585407950407742166299830568841 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G035082F01AtanH2 : Rat := ((2123989850414850398920647710135552930229522292168769447295922149005545013 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G035082F01AtanH3 : Rat := ((1003882727395268363535181610218289486329896990711 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G035082F01AtanH4 : Rat := ((3321411729559275605060495 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G035082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082F01AtanP1 : Rat := ((348252708994958375721 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G035082F01AtanP2 : Rat := ((121279949322327162374181574353370602269841 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G035082F01AtanP3 : Rat := ((42236070898271700544032270707839386413419280295380517104930361 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G035082F01AtanP4 : Rat := ((14708826107626244732005720112825003250810914749522227892668938768018157301378165281 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G035082F01AtanP5 : Rat := ((5122388538116608912598173490288617138141010352621630085097928698323595113591070801994526950758835542601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G035082F01AtanP6 : Rat := ((1783885684923833653285618134018093369781740816416540714411886637942449203509174021282150108342330474696217573363654659590321 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G035082F01AtanH6_exact : hsum (-q11EdgeS001G035082F01AtanDown ^ 2) 6 0 = q11EdgeS001G035082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G035082F01AtanDown = N3.frac (18661530189) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18661530189 : Int) * (18661530189 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348252708994958375721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F01AtanDown ^ 2) = (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) := pow_two q11EdgeS001G035082F01AtanDown
  have hBridge8 : (q11EdgeS001G035082F01AtanDown ^ 2) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F01AtanDown ^ 2)) = N3.frac (-348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G035082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G035082F01AtanH5_exact : hsum (-q11EdgeS001G035082F01AtanDown ^ 2) 5 1 = q11EdgeS001G035082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G035082F01AtanDown = N3.frac (18661530189) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18661530189 : Int) * (18661530189 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348252708994958375721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F01AtanDown ^ 2) = (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) := pow_two q11EdgeS001G035082F01AtanDown
  have hBridge8 : (q11EdgeS001G035082F01AtanDown ^ 2) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F01AtanDown ^ 2)) = N3.frac (-348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-348252708994958375721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F01AtanDown ^ 2)) * q11EdgeS001G035082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082F01AtanDown ^ 2)) * q11EdgeS001G035082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082F01AtanDown ^ 2)) * q11EdgeS001G035082F01AtanH6)) = q11EdgeS001G035082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F01AtanDown ^ 2) 5 0 q11EdgeS001G035082F01AtanH6 q11EdgeS001G035082F01AtanH5 q11EdgeS001G035082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7cf2195d31543899 : q11EdgeS001G035082F01AtanH4 = N3.frac (3321411729559275605060495) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G035082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F01AtanH4_exact : hsum (-q11EdgeS001G035082F01AtanDown ^ 2) 4 2 = q11EdgeS001G035082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G035082F01AtanDown = N3.frac (18661530189) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18661530189 : Int) * (18661530189 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348252708994958375721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F01AtanDown ^ 2) = (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) := pow_two q11EdgeS001G035082F01AtanDown
  have hBridge8 : (q11EdgeS001G035082F01AtanDown ^ 2) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F01AtanDown ^ 2)) = N3.frac (-348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F01AtanH4 = N3.frac (3321411729559275605060495) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7cf2195d31543899
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-348252708994958375721 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-348252708994958375721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F01AtanDown ^ 2)) * q11EdgeS001G035082F01AtanH5) = N3.frac (-348252708994958375721) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-348252708994958375721 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321411729559275605060495 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082F01AtanDown ^ 2)) * q11EdgeS001G035082F01AtanH5)) = N3.frac (3321411729559275605060495) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321411729559275605060495 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321411729559275605060495 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082F01AtanDown ^ 2)) * q11EdgeS001G035082F01AtanH5)) = q11EdgeS001G035082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F01AtanDown ^ 2) 4 1 q11EdgeS001G035082F01AtanH5 q11EdgeS001G035082F01AtanH4 q11EdgeS001G035082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_02ea9dd951803c5d : q11EdgeS001G035082F01AtanH3 = N3.frac (1003882727395268363535181610218289486329896990711) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G035082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F01AtanH3_exact : hsum (-q11EdgeS001G035082F01AtanDown ^ 2) 3 3 = q11EdgeS001G035082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G035082F01AtanDown = N3.frac (18661530189) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18661530189 : Int) * (18661530189 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348252708994958375721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F01AtanDown ^ 2) = (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) := pow_two q11EdgeS001G035082F01AtanDown
  have hBridge8 : (q11EdgeS001G035082F01AtanDown ^ 2) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F01AtanDown ^ 2)) = N3.frac (-348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F01AtanH3 = N3.frac (1003882727395268363535181610218289486329896990711) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_02ea9dd951803c5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F01AtanH4 = N3.frac (3321411729559275605060495) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7cf2195d31543899
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-348252708994958375721 : Int) * (3321411729559275605060495 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-128521181389627532835958896307869954793804655 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F01AtanDown ^ 2)) * q11EdgeS001G035082F01AtanH4) = N3.frac (-128521181389627532835958896307869954793804655) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-128521181389627532835958896307869954793804655 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003882727395268363535181610218289486329896990711 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082F01AtanDown ^ 2)) * q11EdgeS001G035082F01AtanH4)) = N3.frac (1003882727395268363535181610218289486329896990711) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003882727395268363535181610218289486329896990711 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003882727395268363535181610218289486329896990711 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082F01AtanDown ^ 2)) * q11EdgeS001G035082F01AtanH4)) = q11EdgeS001G035082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F01AtanDown ^ 2) 3 2 q11EdgeS001G035082F01AtanH4 q11EdgeS001G035082F01AtanH3 q11EdgeS001G035082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_27ab4f37deb3366b : q11EdgeS001G035082F01AtanH2 = N3.frac (2123989850414850398920647710135552930229522292168769447295922149005545013) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G035082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F01AtanH2_exact : hsum (-q11EdgeS001G035082F01AtanDown ^ 2) 2 4 = q11EdgeS001G035082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G035082F01AtanDown = N3.frac (18661530189) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18661530189 : Int) * (18661530189 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348252708994958375721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F01AtanDown ^ 2) = (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) := pow_two q11EdgeS001G035082F01AtanDown
  have hBridge8 : (q11EdgeS001G035082F01AtanDown ^ 2) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F01AtanDown ^ 2)) = N3.frac (-348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F01AtanH2 = N3.frac (2123989850414850398920647710135552930229522292168769447295922149005545013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_27ab4f37deb3366b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F01AtanH3 = N3.frac (1003882727395268363535181610218289486329896990711) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_02ea9dd951803c5d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-348252708994958375721 : Int) * (1003882727395268363535181610218289486329896990711 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-349604879328649521851419089154181825083854251941922338827062384927631 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F01AtanDown ^ 2)) * q11EdgeS001G035082F01AtanH3) = N3.frac (-349604879328649521851419089154181825083854251941922338827062384927631) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-349604879328649521851419089154181825083854251941922338827062384927631 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2123989850414850398920647710135552930229522292168769447295922149005545013 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082F01AtanDown ^ 2)) * q11EdgeS001G035082F01AtanH3)) = N3.frac (2123989850414850398920647710135552930229522292168769447295922149005545013) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2123989850414850398920647710135552930229522292168769447295922149005545013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2123989850414850398920647710135552930229522292168769447295922149005545013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082F01AtanDown ^ 2)) * q11EdgeS001G035082F01AtanH3)) = q11EdgeS001G035082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F01AtanDown ^ 2) 2 3 q11EdgeS001G035082F01AtanH3 q11EdgeS001G035082F01AtanH2 q11EdgeS001G035082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6f37cfa6ae9e5958 : q11EdgeS001G035082F01AtanH1 = N3.frac (3210105197582576874402521177334764979174897116159466243725408639573585407950407742166299830568841) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G035082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F01AtanH1_exact : hsum (-q11EdgeS001G035082F01AtanDown ^ 2) 1 5 = q11EdgeS001G035082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G035082F01AtanDown = N3.frac (18661530189) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18661530189 : Int) * (18661530189 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348252708994958375721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F01AtanDown ^ 2) = (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) := pow_two q11EdgeS001G035082F01AtanDown
  have hBridge8 : (q11EdgeS001G035082F01AtanDown ^ 2) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F01AtanDown ^ 2)) = N3.frac (-348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F01AtanH1 = N3.frac (3210105197582576874402521177334764979174897116159466243725408639573585407950407742166299830568841) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6f37cfa6ae9e5958
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F01AtanH2 = N3.frac (2123989850414850398920647710135552930229522292168769447295922149005545013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_27ab4f37deb3366b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-348252708994958375721 : Int) * (2123989850414850398920647710135552930229522292168769447295922149005545013 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-739685219284768066455645153096001892275493971989528692586467813433242174794570005556831829373 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F01AtanDown ^ 2)) * q11EdgeS001G035082F01AtanH2) = N3.frac (-739685219284768066455645153096001892275493971989528692586467813433242174794570005556831829373) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-739685219284768066455645153096001892275493971989528692586467813433242174794570005556831829373 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3210105197582576874402521177334764979174897116159466243725408639573585407950407742166299830568841 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082F01AtanDown ^ 2)) * q11EdgeS001G035082F01AtanH2)) = N3.frac (3210105197582576874402521177334764979174897116159466243725408639573585407950407742166299830568841) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3210105197582576874402521177334764979174897116159466243725408639573585407950407742166299830568841 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3210105197582576874402521177334764979174897116159466243725408639573585407950407742166299830568841 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082F01AtanDown ^ 2)) * q11EdgeS001G035082F01AtanH2)) = q11EdgeS001G035082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F01AtanDown ^ 2) 1 4 q11EdgeS001G035082F01AtanH2 q11EdgeS001G035082F01AtanH1 q11EdgeS001G035082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4948bb883fa7bbc2 : q11EdgeS001G035082F01AtanH0 = N3.frac (970492790068754324956085829952618867617334934327645587663351525759743431525839559770092792337297326489489020499548776453) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G035082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F01AtanH0_exact : hsum (-q11EdgeS001G035082F01AtanDown ^ 2) 0 6 = q11EdgeS001G035082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G035082F01AtanDown = N3.frac (18661530189) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18661530189 : Int) * (18661530189 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348252708994958375721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F01AtanDown ^ 2) = (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) := pow_two q11EdgeS001G035082F01AtanDown
  have hBridge8 : (q11EdgeS001G035082F01AtanDown ^ 2) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F01AtanDown ^ 2)) = N3.frac (-348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F01AtanH0 = N3.frac (970492790068754324956085829952618867617334934327645587663351525759743431525839559770092792337297326489489020499548776453) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4948bb883fa7bbc2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F01AtanH1 = N3.frac (3210105197582576874402521177334764979174897116159466243725408639573585407950407742166299830568841) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6f37cfa6ae9e5958
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-348252708994958375721 : Int) * (3210105197582576874402521177334764979174897116159466243725408639573585407950407742166299830568841 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-372642610405642834469718114919776539829841296623018234894423720871152923851709695154728183066994899986293181611169787 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F01AtanDown ^ 2)) * q11EdgeS001G035082F01AtanH1) = N3.frac (-372642610405642834469718114919776539829841296623018234894423720871152923851709695154728183066994899986293181611169787) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-372642610405642834469718114919776539829841296623018234894423720871152923851709695154728183066994899986293181611169787 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970492790068754324956085829952618867617334934327645587663351525759743431525839559770092792337297326489489020499548776453 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082F01AtanDown ^ 2)) * q11EdgeS001G035082F01AtanH1)) = N3.frac (970492790068754324956085829952618867617334934327645587663351525759743431525839559770092792337297326489489020499548776453) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970492790068754324956085829952618867617334934327645587663351525759743431525839559770092792337297326489489020499548776453 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970492790068754324956085829952618867617334934327645587663351525759743431525839559770092792337297326489489020499548776453 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082F01AtanDown ^ 2)) * q11EdgeS001G035082F01AtanH1)) = q11EdgeS001G035082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F01AtanDown ^ 2) 0 5 q11EdgeS001G035082F01AtanH1 q11EdgeS001G035082F01AtanH0 q11EdgeS001G035082F01AtanH1_exact hBridge33
theorem q11EdgeS001G035082F01AtanP0_exact : (q11EdgeS001G035082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G035082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G035082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3d2ff1b68075e476 : q11EdgeS001G035082F01AtanP1 = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G035082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F01AtanP1_exact : (q11EdgeS001G035082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G035082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G035082F01AtanP1 = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3d2ff1b68075e476
  have hBridge2 : q11EdgeS001G035082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082F01AtanDown = N3.frac (18661530189) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18661530189 : Int) * (18661530189 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348252708994958375721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F01AtanDown ^ 2) = (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) := pow_two q11EdgeS001G035082F01AtanDown
  have hBridge10 : (q11EdgeS001G035082F01AtanDown ^ 2) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (348252708994958375721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348252708994958375721 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F01AtanP0 * (q11EdgeS001G035082F01AtanDown ^ 2)) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (348252708994958375721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (348252708994958375721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F01AtanP0 * (q11EdgeS001G035082F01AtanDown ^ 2)) = q11EdgeS001G035082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F01AtanDown ^ 2) 0 q11EdgeS001G035082F01AtanP0 q11EdgeS001G035082F01AtanP1 q11EdgeS001G035082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_51d64db0db431a57 : q11EdgeS001G035082F01AtanP2 = N3.frac (121279949322327162374181574353370602269841) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G035082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F01AtanP2_exact : (q11EdgeS001G035082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G035082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G035082F01AtanP2 = N3.frac (121279949322327162374181574353370602269841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_51d64db0db431a57
  have hBridge2 : q11EdgeS001G035082F01AtanP1 = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3d2ff1b68075e476
  have hBridge3 : q11EdgeS001G035082F01AtanDown = N3.frac (18661530189) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18661530189 : Int) * (18661530189 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348252708994958375721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F01AtanDown ^ 2) = (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) := pow_two q11EdgeS001G035082F01AtanDown
  have hBridge10 : (q11EdgeS001G035082F01AtanDown ^ 2) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (348252708994958375721 : Int) * (348252708994958375721 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (121279949322327162374181574353370602269841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F01AtanP1 * (q11EdgeS001G035082F01AtanDown ^ 2)) = N3.frac (121279949322327162374181574353370602269841) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121279949322327162374181574353370602269841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (121279949322327162374181574353370602269841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F01AtanP1 * (q11EdgeS001G035082F01AtanDown ^ 2)) = q11EdgeS001G035082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F01AtanDown ^ 2) 1 q11EdgeS001G035082F01AtanP1 q11EdgeS001G035082F01AtanP2 q11EdgeS001G035082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_39aa73a42896771d : q11EdgeS001G035082F01AtanP3 = N3.frac (42236070898271700544032270707839386413419280295380517104930361) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G035082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F01AtanP3_exact : (q11EdgeS001G035082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G035082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G035082F01AtanP3 = N3.frac (42236070898271700544032270707839386413419280295380517104930361) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_39aa73a42896771d
  have hBridge2 : q11EdgeS001G035082F01AtanP2 = N3.frac (121279949322327162374181574353370602269841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_51d64db0db431a57
  have hBridge3 : q11EdgeS001G035082F01AtanDown = N3.frac (18661530189) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18661530189 : Int) * (18661530189 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348252708994958375721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F01AtanDown ^ 2) = (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) := pow_two q11EdgeS001G035082F01AtanDown
  have hBridge10 : (q11EdgeS001G035082F01AtanDown ^ 2) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (121279949322327162374181574353370602269841 : Int) * (348252708994958375721 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (42236070898271700544032270707839386413419280295380517104930361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F01AtanP2 * (q11EdgeS001G035082F01AtanDown ^ 2)) = N3.frac (42236070898271700544032270707839386413419280295380517104930361) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42236070898271700544032270707839386413419280295380517104930361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (42236070898271700544032270707839386413419280295380517104930361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F01AtanP2 * (q11EdgeS001G035082F01AtanDown ^ 2)) = q11EdgeS001G035082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F01AtanDown ^ 2) 2 q11EdgeS001G035082F01AtanP2 q11EdgeS001G035082F01AtanP3 q11EdgeS001G035082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7977ec6a0b71841e : q11EdgeS001G035082F01AtanP4 = N3.frac (14708826107626244732005720112825003250810914749522227892668938768018157301378165281) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G035082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F01AtanP4_exact : (q11EdgeS001G035082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G035082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G035082F01AtanP4 = N3.frac (14708826107626244732005720112825003250810914749522227892668938768018157301378165281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7977ec6a0b71841e
  have hBridge2 : q11EdgeS001G035082F01AtanP3 = N3.frac (42236070898271700544032270707839386413419280295380517104930361) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_39aa73a42896771d
  have hBridge3 : q11EdgeS001G035082F01AtanDown = N3.frac (18661530189) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18661530189 : Int) * (18661530189 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348252708994958375721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F01AtanDown ^ 2) = (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) := pow_two q11EdgeS001G035082F01AtanDown
  have hBridge10 : (q11EdgeS001G035082F01AtanDown ^ 2) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42236070898271700544032270707839386413419280295380517104930361 : Int) * (348252708994958375721 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (14708826107626244732005720112825003250810914749522227892668938768018157301378165281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F01AtanP3 * (q11EdgeS001G035082F01AtanDown ^ 2)) = N3.frac (14708826107626244732005720112825003250810914749522227892668938768018157301378165281) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14708826107626244732005720112825003250810914749522227892668938768018157301378165281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (14708826107626244732005720112825003250810914749522227892668938768018157301378165281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F01AtanP3 * (q11EdgeS001G035082F01AtanDown ^ 2)) = q11EdgeS001G035082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F01AtanDown ^ 2) 3 q11EdgeS001G035082F01AtanP3 q11EdgeS001G035082F01AtanP4 q11EdgeS001G035082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_063811cbcdcab2dd : q11EdgeS001G035082F01AtanP5 = N3.frac (5122388538116608912598173490288617138141010352621630085097928698323595113591070801994526950758835542601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G035082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F01AtanP5_exact : (q11EdgeS001G035082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G035082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G035082F01AtanP5 = N3.frac (5122388538116608912598173490288617138141010352621630085097928698323595113591070801994526950758835542601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_063811cbcdcab2dd
  have hBridge2 : q11EdgeS001G035082F01AtanP4 = N3.frac (14708826107626244732005720112825003250810914749522227892668938768018157301378165281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7977ec6a0b71841e
  have hBridge3 : q11EdgeS001G035082F01AtanDown = N3.frac (18661530189) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18661530189 : Int) * (18661530189 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348252708994958375721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F01AtanDown ^ 2) = (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) := pow_two q11EdgeS001G035082F01AtanDown
  have hBridge10 : (q11EdgeS001G035082F01AtanDown ^ 2) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14708826107626244732005720112825003250810914749522227892668938768018157301378165281 : Int) * (348252708994958375721 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5122388538116608912598173490288617138141010352621630085097928698323595113591070801994526950758835542601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F01AtanP4 * (q11EdgeS001G035082F01AtanDown ^ 2)) = N3.frac (5122388538116608912598173490288617138141010352621630085097928698323595113591070801994526950758835542601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5122388538116608912598173490288617138141010352621630085097928698323595113591070801994526950758835542601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5122388538116608912598173490288617138141010352621630085097928698323595113591070801994526950758835542601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F01AtanP4 * (q11EdgeS001G035082F01AtanDown ^ 2)) = q11EdgeS001G035082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F01AtanDown ^ 2) 4 q11EdgeS001G035082F01AtanP4 q11EdgeS001G035082F01AtanP5 q11EdgeS001G035082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0d7e593ea8bff17a : q11EdgeS001G035082F01AtanP6 = N3.frac (1783885684923833653285618134018093369781740816416540714411886637942449203509174021282150108342330474696217573363654659590321) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G035082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F01AtanP6_exact : (q11EdgeS001G035082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G035082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G035082F01AtanP6 = N3.frac (1783885684923833653285618134018093369781740816416540714411886637942449203509174021282150108342330474696217573363654659590321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0d7e593ea8bff17a
  have hBridge2 : q11EdgeS001G035082F01AtanP5 = N3.frac (5122388538116608912598173490288617138141010352621630085097928698323595113591070801994526950758835542601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_063811cbcdcab2dd
  have hBridge3 : q11EdgeS001G035082F01AtanDown = N3.frac (18661530189) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18661530189 : Int) * (18661530189 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (348252708994958375721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F01AtanDown ^ 2) = (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanDown) := pow_two q11EdgeS001G035082F01AtanDown
  have hBridge10 : (q11EdgeS001G035082F01AtanDown ^ 2) = N3.frac (348252708994958375721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5122388538116608912598173490288617138141010352621630085097928698323595113591070801994526950758835542601 : Int) * (348252708994958375721 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1783885684923833653285618134018093369781740816416540714411886637942449203509174021282150108342330474696217573363654659590321 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F01AtanP5 * (q11EdgeS001G035082F01AtanDown ^ 2)) = N3.frac (1783885684923833653285618134018093369781740816416540714411886637942449203509174021282150108342330474696217573363654659590321) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1783885684923833653285618134018093369781740816416540714411886637942449203509174021282150108342330474696217573363654659590321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1783885684923833653285618134018093369781740816416540714411886637942449203509174021282150108342330474696217573363654659590321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F01AtanP5 * (q11EdgeS001G035082F01AtanDown ^ 2)) = q11EdgeS001G035082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F01AtanDown ^ 2) 5 q11EdgeS001G035082F01AtanP5 q11EdgeS001G035082F01AtanP6 q11EdgeS001G035082F01AtanP5_exact hBridge19
def q11EdgeS001G035082F01AtanSeries : QI := ⟨((71157810920610867127780983223741330349005959376965521115569281167495742180534820147885215538694471989076265781433352280328545034742713803087805856182209859 : Rat) / (5005 * 2 ^ 507)), ((71157810922518136622937204580087030563889705736686529648888080758124697790470343701667354441702607384518094236016477283394501908701666887219990935160189629 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G035082F01AtanShifted : QI := ⟨((71157810920610867127780983223741330349005959376965521115569281167495742180534820147885215538694471989076265781433352280328545034742713803087805856182209859 : Rat) / (5005 * 2 ^ 507)), ((71157810922518136622937204580087030563889705736686529648888080758124697790470343701667354441702607384518094236016477283394501908701666887219990935160189629 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G035082F01AtanPositive : QI := ⟨((61472017742001793841804854080299646059236879667075871843245545813916159051772615691341843971846966941499251236710238277211809960704680718604433080283663901949269394889719 : Rat) / (95462799072265625 * 2 ^ 507)), ((61472017742038172120644757838378385642307825322833760143906616587851745995277109451719111326424061762087247132369140659094509490363119467986240594381750447150159400756233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G035082F01AtanValue : QI := ⟨((844900045665 : Rat) / 549755813888), ((422450022833 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_aade0da23c767271 : q11EdgeS001G035082F01AtanSeries.lo = N3.frac (71157810920610867127780983223741330349005959376965521115569281167495742180534820147885215538694471989076265781433352280328545034742713803087805856182209859) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6841d807d7a20f98 : q11EdgeS001G035082F01AtanSeries.hi = N3.frac (71157810922518136622937204580087030563889705736686529648888080758124697790470343701667354441702607384518094236016477283394501908701666887219990935160189629) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F01AtanSeries_exact : atser q11EdgeS001G035082F01AtanRatio = q11EdgeS001G035082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G035082F01AtanRatio q11EdgeS001G035082F01AtanDown q11EdgeS001G035082F01AtanUp q11EdgeS001G035082F01AtanH0 q11EdgeS001G035082F01AtanP6 q11EdgeS001G035082F01AtanSeries
    q11EdgeS001G035082F01AtanDown_exact q11EdgeS001G035082F01AtanUp_exact q11EdgeS001G035082F01AtanH0_exact q11EdgeS001G035082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F01AtanDown = N3.frac (18661530189) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G035082F01AtanUp = N3.frac (37323060379) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G035082F01AtanH0 = N3.frac (970492790068754324956085829952618867617334934327645587663351525759743431525839559770092792337297326489489020499548776453) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4948bb883fa7bbc2
  have hBridge7 : q11EdgeS001G035082F01AtanP6 = N3.frac (1783885684923833653285618134018093369781740816416540714411886637942449203509174021282150108342330474696217573363654659590321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0d7e593ea8bff17a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (18661530189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18661530189 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G035082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (18661530189 : Int) * (970492790068754324956085829952618867617334934327645587663351525759743431525839559770092792337297326489489020499548776453 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (18110880500074898220792311814935917437651890376679690551472280466884663208313909278220056543533781928952588747236369352655671839617 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanH0) = N3.frac (18110880500074898220792311814935917437651890376679690551472280466884663208313909278220056543533781928952588747236369352655671839617) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18661530189 : Int) * (1783885684923833653285618134018093369781740816416540714411886637942449203509174021282150108342330474696217573363654659590321 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (33290036562931063886403721847504497292402696586530781340945049874408728655885455736611372733660020900158164849438163705315293713700669 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanP6) = N3.frac (33290036562931063886403721847504497292402696586530781340945049874408728655885455736611372733660020900158164849438163705315293713700669) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (33290036562931063886403721847504497292402696586530781340945049874408728655885455736611372733660020900158164849438163705315293713700669 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (33290036562931063886403721847504497292402696586530781340945049874408728655885455736611372733660020900158164849438163705315293713700669 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanP6) / (13 : Rat)) = N3.frac (33290036562931063886403721847504497292402696586530781340945049874408728655885455736611372733660020900158164849438163705315293713700669) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((18110880500074898220792311814935917437651890376679690551472280466884663208313909278220056543533781928952588747236369352655671839617 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (33290036562931063886403721847504497292402696586530781340945049874408728655885455736611372733660020900158164849438163705315293713700669 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (71157810920610867127780983223741330349005959376965521115569281167495742180534820147885215538694471989076265781433352280328545034742713803087805856182209859 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanH0) - ((q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanP6) / (13 : Rat))) = N3.frac (71157810920610867127780983223741330349005959376965521115569281167495742180534820147885215538694471989076265781433352280328545034742713803087805856182209859) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((18110880500074898220792311814935917437651890376679690551472280466884663208313909278220056543533781928952588747236369352655671839617 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (33290036562931063886403721847504497292402696586530781340945049874408728655885455736611372733660020900158164849438163705315293713700669 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (71157810920610867153414311377198249541536825199543984030719357539124443813062508551179936603726272906267022786351568373450331968810099856180582015731724989 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanH0) + ((q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanP6) / (13 : Rat))) = N3.frac (71157810920610867153414311377198249541536825199543984030719357539124443813062508551179936603726272906267022786351568373450331968810099856180582015731724989) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((37323060379 : Int) * 549755813888 - (18661530189 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G035082F01AtanUp - q11EdgeS001G035082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((71157810920610867153414311377198249541536825199543984030719357539124443813062508551179936603726272906267022786351568373450331968810099856180582015731724989 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (71157810922518136622937204580087030563889705736686529648888080758124697790470343701667354441702607384518094236016477283394501908701666887219990935160189629 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanH0) + ((q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G035082F01AtanUp - q11EdgeS001G035082F01AtanDown)) = N3.frac (71157810922518136622937204580087030563889705736686529648888080758124697790470343701667354441702607384518094236016477283394501908701666887219990935160189629) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G035082F01AtanSeries.lo = N3.frac (71157810920610867127780983223741330349005959376965521115569281167495742180534820147885215538694471989076265781433352280328545034742713803087805856182209859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aade0da23c767271
  have hBridge52 : q11EdgeS001G035082F01AtanSeries.hi = N3.frac (71157810922518136622937204580087030563889705736686529648888080758124697790470343701667354441702607384518094236016477283394501908701666887219990935160189629) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6841d807d7a20f98
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (71157810920610867127780983223741330349005959376965521115569281167495742180534820147885215538694471989076265781433352280328545034742713803087805856182209859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (71157810920610867127780983223741330349005959376965521115569281167495742180534820147885215538694471989076265781433352280328545034742713803087805856182209859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanH0) - ((q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanP6) / (13 : Rat))) = q11EdgeS001G035082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (71157810922518136622937204580087030563889705736686529648888080758124697790470343701667354441702607384518094236016477283394501908701666887219990935160189629 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (71157810922518136622937204580087030563889705736686529648888080758124697790470343701667354441702607384518094236016477283394501908701666887219990935160189629 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanH0) + ((q11EdgeS001G035082F01AtanDown * q11EdgeS001G035082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G035082F01AtanUp - q11EdgeS001G035082F01AtanDown)) = q11EdgeS001G035082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_25804a7c06543061 : q11EdgeS001G035082F01AtanShifted.lo = N3.frac (71157810920610867127780983223741330349005959376965521115569281167495742180534820147885215538694471989076265781433352280328545034742713803087805856182209859) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c11f81b1ae4ec96 : q11EdgeS001G035082F01AtanShifted.hi = N3.frac (71157810922518136622937204580087030563889705736686529648888080758124697790470343701667354441702607384518094236016477283394501908701666887219990935160189629) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F01AtanShifted_exact : atanS q11EdgeS001G035082F01AtanReduced = q11EdgeS001G035082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G035082F01AtanReduced q11EdgeS001G035082F01AtanRatio q11EdgeS001G035082F01AtanIndex q11EdgeS001G035082F01AtanSeries q11EdgeS001G035082F01AtanShifted
    q11EdgeS001G035082F01AtanIndex_exact q11EdgeS001G035082F01AtanRatio_exact q11EdgeS001G035082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F01AtanSeries.lo = N3.frac (71157810920610867127780983223741330349005959376965521115569281167495742180534820147885215538694471989076265781433352280328545034742713803087805856182209859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aade0da23c767271
  have hBridge5 : q11EdgeS001G035082F01AtanSeries.hi = N3.frac (71157810922518136622937204580087030563889705736686529648888080758124697790470343701667354441702607384518094236016477283394501908701666887219990935160189629) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6841d807d7a20f98
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (71157810920610867127780983223741330349005959376965521115569281167495742180534820147885215538694471989076265781433352280328545034742713803087805856182209859 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (71157810920610867127780983223741330349005959376965521115569281167495742180534820147885215538694471989076265781433352280328545034742713803087805856182209859 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G035082F01AtanSeries.lo) = N3.frac (71157810920610867127780983223741330349005959376965521115569281167495742180534820147885215538694471989076265781433352280328545034742713803087805856182209859) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (71157810922518136622937204580087030563889705736686529648888080758124697790470343701667354441702607384518094236016477283394501908701666887219990935160189629 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (71157810922518136622937204580087030563889705736686529648888080758124697790470343701667354441702607384518094236016477283394501908701666887219990935160189629 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G035082F01AtanSeries.hi) = N3.frac (71157810922518136622937204580087030563889705736686529648888080758124697790470343701667354441702607384518094236016477283394501908701666887219990935160189629) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G035082F01AtanShifted.lo = N3.frac (71157810920610867127780983223741330349005959376965521115569281167495742180534820147885215538694471989076265781433352280328545034742713803087805856182209859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_25804a7c06543061
  have hBridge17 : q11EdgeS001G035082F01AtanShifted.hi = N3.frac (71157810922518136622937204580087030563889705736686529648888080758124697790470343701667354441702607384518094236016477283394501908701666887219990935160189629) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c11f81b1ae4ec96
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (71157810920610867127780983223741330349005959376965521115569281167495742180534820147885215538694471989076265781433352280328545034742713803087805856182209859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (71157810920610867127780983223741330349005959376965521115569281167495742180534820147885215538694471989076265781433352280328545034742713803087805856182209859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G035082F01AtanSeries.lo) = q11EdgeS001G035082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (71157810922518136622937204580087030563889705736686529648888080758124697790470343701667354441702607384518094236016477283394501908701666887219990935160189629 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (71157810922518136622937204580087030563889705736686529648888080758124697790470343701667354441702607384518094236016477283394501908701666887219990935160189629 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G035082F01AtanSeries.hi) = q11EdgeS001G035082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G035082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_40a810245dffe43a : q11EdgeS001G035082F01AtanPositive.lo = N3.frac (61472017742001793841804854080299646059236879667075871843245545813916159051772615691341843971846966941499251236710238277211809960704680718604433080283663901949269394889719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_036da33b06374f7a : q11EdgeS001G035082F01AtanPositive.hi = N3.frac (61472017742038172120644757838378385642307825322833760143906616587851745995277109451719111326424061762087247132369140659094509490363119467986240594381750447150159400756233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F01AtanPositive_exact : atanP q11EdgeS001G035082F01AtanMagnitude = q11EdgeS001G035082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G035082F01AtanMagnitude q11EdgeS001G035082F01AtanReduced q11EdgeS001G035082F01AtanShifted q11EdgeS001G035082F01AtanPositive
    q11EdgeS001G035082F01AtanReduced_exact q11EdgeS001G035082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F01AtanMagnitude = N3.frac (19554682181437624353829) (663786144050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt7 : (1 : Int) * 663786144050000000000 < (19554682181437624353829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18890896037387624353828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G035082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G035082F01AtanShifted.lo = N3.frac (71157810920610867127780983223741330349005959376965521115569281167495742180534820147885215538694471989076265781433352280328545034742713803087805856182209859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_25804a7c06543061
  have hBridge24 : q11EdgeS001G035082F01AtanShifted.hi = N3.frac (71157810922518136622937204580087030563889705736686529648888080758124697790470343701667354441702607384518094236016477283394501908701666887219990935160189629) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c11f81b1ae4ec96
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (71157810922518136622937204580087030563889705736686529648888080758124697790470343701667354441702607384518094236016477283394501908701666887219990935160189629 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61472017742001793841804854080299646059236879667075871843245545813916159051772615691341843971846966941499251236710238277211809960704680718604433080283663901949269394889719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082F01AtanShifted.hi) = N3.frac (61472017742001793841804854080299646059236879667075871843245545813916159051772615691341843971846966941499251236710238277211809960704680718604433080283663901949269394889719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (71157810920610867127780983223741330349005959376965521115569281167495742180534820147885215538694471989076265781433352280328545034742713803087805856182209859 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61472017742038172120644757838378385642307825322833760143906616587851745995277109451719111326424061762087247132369140659094509490363119467986240594381750447150159400756233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082F01AtanShifted.lo) = N3.frac (61472017742038172120644757838378385642307825322833760143906616587851745995277109451719111326424061762087247132369140659094509490363119467986240594381750447150159400756233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G035082F01AtanPositive.lo = N3.frac (61472017742001793841804854080299646059236879667075871843245545813916159051772615691341843971846966941499251236710238277211809960704680718604433080283663901949269394889719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_40a810245dffe43a
  have hBridge46 : q11EdgeS001G035082F01AtanPositive.hi = N3.frac (61472017742038172120644757838378385642307825322833760143906616587851745995277109451719111326424061762087247132369140659094509490363119467986240594381750447150159400756233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_036da33b06374f7a
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61472017742001793841804854080299646059236879667075871843245545813916159051772615691341843971846966941499251236710238277211809960704680718604433080283663901949269394889719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61472017742001793841804854080299646059236879667075871843245545813916159051772615691341843971846966941499251236710238277211809960704680718604433080283663901949269394889719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082F01AtanShifted.hi) = q11EdgeS001G035082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61472017742038172120644757838378385642307825322833760143906616587851745995277109451719111326424061762087247132369140659094509490363119467986240594381750447150159400756233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61472017742038172120644757838378385642307825322833760143906616587851745995277109451719111326424061762087247132369140659094509490363119467986240594381750447150159400756233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082F01AtanShifted.lo) = q11EdgeS001G035082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G035082F01AtanValue_exact : atanI q11EdgeS001G035082F01AtanArgument = q11EdgeS001G035082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G035082F01AtanArgument q11EdgeS001G035082F01AtanMagnitude q11EdgeS001G035082F01AtanPositive q11EdgeS001G035082F01AtanValue
    q11EdgeS001G035082F01AtanMagnitude_exact q11EdgeS001G035082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F01AtanArgument = N3.frac (19554682181437624353829) (663786144050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt7 : (0 : Int) * 663786144050000000000 ≤ (19554682181437624353829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19554682181437624353829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G035082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082F01AtanPositive.lo = N3.frac (61472017742001793841804854080299646059236879667075871843245545813916159051772615691341843971846966941499251236710238277211809960704680718604433080283663901949269394889719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_40a810245dffe43a
  have hBridge10 : q11EdgeS001G035082F01AtanPositive.hi = N3.frac (61472017742038172120644757838378385642307825322833760143906616587851745995277109451719111326424061762087247132369140659094509490363119467986240594381750447150159400756233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_036da33b06374f7a
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1689800091330 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61472017742001793841804854080299646059236879667075871843245545813916159051772615691341843971846966941499251236710238277211809960704680718604433080283663901949269394889719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24286345684214186265978447508861854762667435706942699375258254544274077619419883847167793029077937830119467038213935633969763165288603444064273721308851749133473697234944 rfl
  have hInt13 : (61472017742001793841804854080299646059236879667075871843245545813916159051772615691341843971846966941499251236710238277211809960704680718604433080283663901949269394889719 : Int) * 1099511627776 < ((1689800091330 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15711994141274558996267681477032026479628202575395042986469951748013885395730009090309665008253972097957163464858423143865032657494981497908161045743948250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G035082F01AtanPositive.lo) = N3.frac (1689800091330) 1099511627776 := root129_rdn_cert (1689800091330 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1689800091332 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61472017742038172120644757838378385642307825322833760143906616587851745995277109451719111326424061762087247132369140659094509490363119467986240594381750447150159400756233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24286346441677238952066987883707004374363309836845380538587362278584599047514511807497225261552072583569646504472108203994545970089912049187044795010823023354471207927807 rfl
  have hInt17 : (61472017742038172120644757838378385642307825322833760143906616587851745995277109451719111326424061762087247132369140659094509490363119467986240594381750447150159400756233 : Int) * 1099511627776 ≤ (1689800091332 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15711993383811506310179141102186876867932328445492361823140844013703363967635381129980232775779837344506983998600250573840249852693672892785389972041976976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G035082F01AtanPositive.hi) = N3.frac (1689800091332) 1099511627776 := root129_rup_cert (1689800091332 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G035082F01AtanValue.lo = N3.frac (844900045665) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G035082F01AtanValue.hi = N3.frac (422450022833) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1689800091330 : Int) * 549755813888 = (844900045665 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G035082F01AtanPositive.lo) = q11EdgeS001G035082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1689800091332 : Int) * 274877906944 = (422450022833 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G035082F01AtanPositive.hi) = q11EdgeS001G035082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G035082F01 : EV := ⟨⟨((1770714556281 : Rat) / 1099511627776), ((885357278143 : Rat) / 549755813888)⟩, ⟨((1496432533805 : Rat) / 1099511627776), ((748216266903 : Rat) / 549755813888)⟩, ⟨((844900045665 : Rat) / 549755813888), ((422450022833 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G035082F01AtU_exact : edge q11EdgeS001G035082F01U q11EdgeS001G035082Y = q11EdgeS001G035082F01 := by
  refine q11Edge082_exact q11EdgeS001G035082F01U q11EdgeS001G035082Y q11EdgeS001G035082F01LogArgument q11EdgeS001G035082F01AtanArgument q11EdgeS001G035082F01LogValue q11EdgeS001G035082F01AtanValue q11EdgeS001G035082F01
    q11EdgeS001G035082F01LogArgument_exact q11EdgeS001G035082F01AtanArgument_exact q11EdgeS001G035082F01LogValue_exact q11EdgeS001G035082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F01U = N3.frac (19554682181437624353829) (5016804105376814605000) := rfl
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
  have hInt18 : (0 : Int) * 5016804105376814605000 ≤ (19554682181437624353829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19554682181437624353829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G035082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003360821075362921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003360821075362920 rfl
  have hInt22 : (0 : Int) * 1003360821075362921 ≤ (132757228810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132757228810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G035082F01LogValue.lo = N3.frac (1496432533805) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G035082F01LogValue.hi = N3.frac (748216266903) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1496432533805 : Int) * (1099511627776 : Int) = (1496432533805 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F01LogValue.lo) = N3.frac (1496432533805) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (748216266903 : Int) * (549755813888 : Int) = (748216266903 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F01LogValue.hi) = N3.frac (748216266903) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G035082F01AtanValue.lo = N3.frac (844900045665) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G035082F01AtanValue.hi = N3.frac (422450022833) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1496432533805 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (396920906029 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F01LogValue.lo) - (1 : Rat)) = N3.frac (396920906029) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5516034448136180860193320468480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19554682181437624353829 : Int) * (396920906029 : Int) * (5516034448136180860193320468480000 : Int) = (7761662168565364024271162355335041 : Int) * 5016804105376814605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F01LogValue.lo) - (1 : Rat))) = N3.frac (7761662168565364024271162355335041) (5516034448136180860193320468480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4309401912606391297026031616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (132757228810000000 : Int) * (844900045665 : Int) * (4309401912606391297026031616 : Int) = (876301474093186356317578125 : Int) * 1003360821075362921 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G035082Y * q11EdgeS001G035082F01AtanValue.lo) = N3.frac (876301474093186356317578125) (4309401912606391297026031616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5516034448136180860193320468480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4309401912606391297026031616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5516034448136180860193320468480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7761662168565364024271162355335041 : Int) * 4309401912606391297026031616 + (876301474093186356317578125 : Int) * 5516034448136180860193320468480000) * (5516034448136180860193320468480000 : Int) = (8883328055404642560357662355335041 : Int) * 5516034448136180860193320468480000 * 4309401912606391297026031616 := rfl
  have hBridge57 : ((q11EdgeS001G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F01AtanValue.lo)) = N3.frac (8883328055404642560357662355335041) (5516034448136180860193320468480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((748216266903 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (198460453015 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F01LogValue.hi) - (1 : Rat)) = N3.frac (198460453015) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (551603444813618086019332046848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19554682181437624353829 : Int) * (198460453015 : Int) * (551603444813618086019332046848000 : Int) = (776166216858491870645259997968887 : Int) * 5016804105376814605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F01LogValue.hi) - (1 : Rat))) = N3.frac (776166216858491870645259997968887) (551603444813618086019332046848000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2154700956303195648513015808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (132757228810000000 : Int) * (422450022833 : Int) * (2154700956303195648513015808 : Int) = (438150737047111761083828125 : Int) * 1003360821075362921 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G035082Y * q11EdgeS001G035082F01AtanValue.hi) = N3.frac (438150737047111761083828125) (2154700956303195648513015808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (551603444813618086019332046848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2154700956303195648513015808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (551603444813618086019332046848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((776166216858491870645259997968887 : Int) * 2154700956303195648513015808 + (438150737047111761083828125 : Int) * 551603444813618086019332046848000) * (551603444813618086019332046848000 : Int) = (888332805542552481482719997968887 : Int) * 551603444813618086019332046848000 * 2154700956303195648513015808 := rfl
  have hBridge77 : ((q11EdgeS001G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F01AtanValue.hi)) = N3.frac (888332805542552481482719997968887) (551603444813618086019332046848000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5516034448136180860193320468480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1770714556281 : Int) * 5516034448136180860193320468480000 ≤ (8883328055404642560357662355335041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3999056567121315844030801238818816 rfl
  have hInt80 : (8883328055404642560357662355335041 : Int) * 1099511627776 < ((1770714556281 : Int)+1) * 5516034448136180860193320468480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1516977881014865016162519229661183 rfl
  have hBridge81 : (rdn ((q11EdgeS001G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F01AtanValue.lo))) = N3.frac (1770714556281) 1099511627776 := root129_rdn_cert (1770714556281 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (551603444813618086019332046848000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1770714556286 : Int)-1) * 551603444813618086019332046848000 < (888332805542552481482719997968887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 489520037801055716261206333325311 rfl
  have hInt84 : (888332805542552481482719997968887 : Int) * 1099511627776 ≤ (1770714556286 : Int) * 551603444813618086019332046848000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62083407012562369758125713522688 rfl
  have hBridge85 : (rup ((q11EdgeS001G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F01AtanValue.hi))) = N3.frac (1770714556286) 1099511627776 := root129_rup_cert (1770714556286 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G035082F01.g.lo = N3.frac (1770714556281) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1770714556281 : Int) * 1099511627776 = (1770714556281 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F01AtanValue.lo))) = q11EdgeS001G035082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G035082F01.g.hi = N3.frac (885357278143) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1770714556286 : Int) * 549755813888 = (885357278143 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G035082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F01AtanValue.hi))) = q11EdgeS001G035082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G035082F01.l.lo = N3.frac (1496432533805) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1496432533805 : Int) * 1099511627776 = (1496432533805 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F01LogValue.lo) = q11EdgeS001G035082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G035082F01.l.hi = N3.frac (748216266903) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (748216266903 : Int) * 549755813888 = (748216266903 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F01LogValue.hi) = q11EdgeS001G035082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G035082F01.a.lo = N3.frac (844900045665) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (844900045665 : Int) * 549755813888 = (844900045665 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G035082F01AtanValue.lo = q11EdgeS001G035082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G035082F01.a.hi = N3.frac (422450022833) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (422450022833 : Int) * 274877906944 = (422450022833 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G035082F01AtanValue.hi = q11EdgeS001G035082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G035082F01_exact : edge (q11EdgeS001G035082X + frequencyEdge 1) q11EdgeS001G035082Y = q11EdgeS001G035082F01 := by
  rw [q11EdgeS001G035082F01U_exact]
  exact q11EdgeS001G035082F01AtU_exact

end Li2Lean.P0.Q11Data
end
