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
def q11EdgeS001G035082F03U : Rat := ((29588290392191253563829 : Rat) / 5016804105376814605000)
def q11EdgeS001G035082F03LogArgument : Rat := ((875907540377670012984593796787613293377141241 : Rat) / 25168323431725661139517896296541306025000000)
def q11EdgeS001G035082F03AtanArgument : Rat := ((29588290392191253563829 : Rat) / 663786144050000000000)
theorem q11EdgeS001G035082F03U_exact : q11EdgeS001G035082X + frequencyEdge 3 = q11EdgeS001G035082F03U := by
  have hBridge1 : q11EdgeS001G035082X = N3.frac (12029476023372402446329) (5016804105376814605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029476023372402446329 : Int) * 2 + (7 : Int) * 5016804105376814605000) * (5016804105376814605000 : Int) = (29588290392191253563829 : Int) * 5016804105376814605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G035082X + frequencyEdge 3) = N3.frac (29588290392191253563829) (5016804105376814605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G035082F03U = N3.frac (29588290392191253563829) (5016804105376814605000) := rfl
  have hInt9 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29588290392191253563829 : Int) * 5016804105376814605000 = (29588290392191253563829 : Int) * 5016804105376814605000 := rfl
  have hBridge12 : (q11EdgeS001G035082X + frequencyEdge 3) = q11EdgeS001G035082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G035082F03LogArgument_exact : q11EdgeS001G035082F03U ^ 2 + q11EdgeS001G035082Y ^ 2 = q11EdgeS001G035082F03LogArgument := by
  have hBridge1 : q11EdgeS001G035082F03U = N3.frac (29588290392191253563829) (5016804105376814605000) := rfl
  have hInt2 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29588290392191253563829 : Int) * (29588290392191253563829 : Int) * (25168323431725661139517896296541306025000000 : Int) = (875466928332637245634191296787613293377141241 : Int) * 5016804105376814605000 * 5016804105376814605000 := rfl
  have hBridge6 : (q11EdgeS001G035082F03U * q11EdgeS001G035082F03U) = N3.frac (875466928332637245634191296787613293377141241) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F03U ^ 2) = (q11EdgeS001G035082F03U * q11EdgeS001G035082F03U) := pow_two q11EdgeS001G035082F03U
  have hBridge8 : (q11EdgeS001G035082F03U ^ 2) = N3.frac (875466928332637245634191296787613293377141241) (25168323431725661139517896296541306025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((875466928332637245634191296787613293377141241 : Int) * 1006732937269026445580715851861652241 + (17624481801310694016100000000000000 : Int) * 25168323431725661139517896296541306025000000) * (25168323431725661139517896296541306025000000 : Int) = (875907540377670012984593796787613293377141241 : Int) * 25168323431725661139517896296541306025000000 * 1006732937269026445580715851861652241 := rfl
  have hBridge21 : ((q11EdgeS001G035082F03U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = N3.frac (875907540377670012984593796787613293377141241) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G035082F03LogArgument = N3.frac (875907540377670012984593796787613293377141241) (25168323431725661139517896296541306025000000) := rfl
  have hInt23 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (875907540377670012984593796787613293377141241 : Int) * 25168323431725661139517896296541306025000000 = (875907540377670012984593796787613293377141241 : Int) * 25168323431725661139517896296541306025000000 := rfl
  have hBridge26 : ((q11EdgeS001G035082F03U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = q11EdgeS001G035082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G035082F03AtanArgument_exact : q11EdgeS001G035082F03U / q11EdgeS001G035082Y = q11EdgeS001G035082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G035082F03U = N3.frac (29588290392191253563829) (5016804105376814605000) := rfl
  have hBridge2 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (132757228810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29588290392191253563829 : Int) * 1003360821075362921 * (663786144050000000000 : Int) = (29588290392191253563829 : Int) * 5016804105376814605000 * (132757228810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G035082F03U / q11EdgeS001G035082Y) = N3.frac (29588290392191253563829) (663786144050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G035082F03AtanArgument = N3.frac (29588290392191253563829) (663786144050000000000) := rfl
  have hInt10 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29588290392191253563829 : Int) * 663786144050000000000 = (29588290392191253563829 : Int) * 663786144050000000000 := rfl
  have hBridge13 : (q11EdgeS001G035082F03U / q11EdgeS001G035082Y) = q11EdgeS001G035082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G035082F03LogK : Int := 5
def q11EdgeS001G035082F03LogDown : Rat := ((74736687377 : Rat) / 68719476736)
def q11EdgeS001G035082F03LogUp : Rat := ((1195786998033 : Rat) / 1099511627776)
def q11EdgeS001G035082F03LogY : Rat := ((6017210641 : Rat) / 143456164113)
theorem q11EdgeS001G035082F03LogK_exact : logRed q11EdgeS001G035082F03LogArgument = q11EdgeS001G035082F03LogK := by
  have hBridge1 : q11EdgeS001G035082F03LogArgument = N3.frac (875907540377670012984593796787613293377141241) (25168323431725661139517896296541306025000000) := rfl
  have hInt2 : (25168323431725661139517896296541306025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1534862314747602305630240002123600910332361 : Int) * 875907540377670012984593796787613293377141241 + (-53416250731833955085840697125466001845614614 : Int) * 25168323431725661139517896296541306025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G035082F03LogArgument.num = (875907540377670012984593796787613293377141241 : Int) ∧ q11EdgeS001G035082F03LogArgument.den = (25168323431725661139517896296541306025000000 : Nat) := N3.canonical hInt2 (1534862314747602305630240002123600910332361) (-53416250731833955085840697125466001845614614) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 875907540377670012984593796787613293377141241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (875907540377670012984593796787613293377141241 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 875907540377670012984593796787613293377141241 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25168323431725661139517896296541306025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25168323431725661139517896296541306025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25168323431725661139517896296541306025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (805386349815221156464572681489321792800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (875907540377670012984593796787613293377141241 : Int) * 1 * (805386349815221156464572681489321792800000000 : Int) = (875907540377670012984593796787613293377141241 : Int) * 25168323431725661139517896296541306025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G035082F03LogArgument / pow2z (5 : Int)) = N3.frac (875907540377670012984593796787613293377141241) (805386349815221156464572681489321792800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (805386349815221156464572681489321792800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 805386349815221156464572681489321792799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (875907540377670012984593796787613293377141241 : Int) * 3 ≤ (4 : Int) * 805386349815221156464572681489321792800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 593822778127874586904509335594447291068576277 rfl
  have hBridge42 : (q11EdgeS001G035082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (805386349815221156464572681489321792800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 805386349815221156464572681489321792799999999 rfl
  have hInt45 : (2 : Int) * 805386349815221156464572681489321792800000000 ≤ (875907540377670012984593796787613293377141241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016949921502567726024636027384196294531423723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G035082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G035082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G035082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 875907540377670012984593796787613293377141241 : Int) - (Nat.log2 25168323431725661139517896296541306025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G035082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G035082F03LogDown_exact : rdn (q11EdgeS001G035082F03LogArgument / pow2z q11EdgeS001G035082F03LogK) = q11EdgeS001G035082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G035082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G035082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F03LogArgument = N3.frac (875907540377670012984593796787613293377141241) (25168323431725661139517896296541306025000000) := rfl
  have hInt10 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (805386349815221156464572681489321792800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (875907540377670012984593796787613293377141241 : Int) * 1 * (805386349815221156464572681489321792800000000 : Int) = (875907540377670012984593796787613293377141241 : Int) * 25168323431725661139517896296541306025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F03LogArgument / pow2z q11EdgeS001G035082F03LogK) = N3.frac (875907540377670012984593796787613293377141241) (805386349815221156464572681489321792800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (805386349815221156464572681489321792800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1195786998032 : Int) * 805386349815221156464572681489321792800000000 ≤ (875907540377670012984593796787613293377141241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 430877189927044358308250479168494391770710016 rfl
  have hInt18 : (875907540377670012984593796787613293377141241 : Int) * 1099511627776 < ((1195786998032 : Int)+1) * 805386349815221156464572681489321792800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374509159888176798156322202320827401029289983 rfl
  have hBridge19 : (rdn (q11EdgeS001G035082F03LogArgument / pow2z q11EdgeS001G035082F03LogK)) = N3.frac (1195786998032) 1099511627776 := root129_rdn_cert (1195786998032 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082F03LogDown = N3.frac (74736687377) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1195786998032 : Int) * 68719476736 = (74736687377 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G035082F03LogArgument / pow2z q11EdgeS001G035082F03LogK)) = q11EdgeS001G035082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082F03LogUp_exact : rup (q11EdgeS001G035082F03LogArgument / pow2z q11EdgeS001G035082F03LogK) = q11EdgeS001G035082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G035082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G035082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F03LogArgument = N3.frac (875907540377670012984593796787613293377141241) (25168323431725661139517896296541306025000000) := rfl
  have hInt10 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (805386349815221156464572681489321792800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (875907540377670012984593796787613293377141241 : Int) * 1 * (805386349815221156464572681489321792800000000 : Int) = (875907540377670012984593796787613293377141241 : Int) * 25168323431725661139517896296541306025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F03LogArgument / pow2z q11EdgeS001G035082F03LogK) = N3.frac (875907540377670012984593796787613293377141241) (805386349815221156464572681489321792800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (805386349815221156464572681489321792800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1195786998033 : Int)-1) * 805386349815221156464572681489321792800000000 < (875907540377670012984593796787613293377141241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 430877189927044358308250479168494391770710015 rfl
  have hInt18 : (875907540377670012984593796787613293377141241 : Int) * 1099511627776 ≤ (1195786998033 : Int) * 805386349815221156464572681489321792800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 374509159888176798156322202320827401029289984 rfl
  have hBridge19 : (rup (q11EdgeS001G035082F03LogArgument / pow2z q11EdgeS001G035082F03LogK)) = N3.frac (1195786998033) 1099511627776 := root129_rup_cert (1195786998033 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082F03LogUp = N3.frac (1195786998033) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1195786998033 : Int) * 1099511627776 = (1195786998033 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G035082F03LogArgument / pow2z q11EdgeS001G035082F03LogK)) = q11EdgeS001G035082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082F03LogY_exact : logCoordinate q11EdgeS001G035082F03LogDown = q11EdgeS001G035082F03LogY := by
  have hBridge1 : q11EdgeS001G035082F03LogDown = N3.frac (74736687377) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((74736687377 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (6017210641 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS001G035082F03LogDown - (1 : Rat)) = N3.frac (6017210641) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((74736687377 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (143456164113 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS001G035082F03LogDown + (1 : Rat)) = N3.frac (143456164113) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6017210641 : Int) * 68719476736 * (143456164113 : Int) = (6017210641 : Int) * 68719476736 * (143456164113 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G035082F03LogDown - (1 : Rat)) / (q11EdgeS001G035082F03LogDown + (1 : Rat))) = N3.frac (6017210641) (143456164113) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G035082F03LogDown = ((q11EdgeS001G035082F03LogDown - (1 : Rat)) / (q11EdgeS001G035082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G035082F03LogDown = N3.frac (6017210641) (143456164113) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G035082F03LogY = N3.frac (6017210641) (143456164113) := rfl
  have hInt23 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6017210641 : Int) * 143456164113 = (6017210641 : Int) * 143456164113 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G035082F03LogDown = q11EdgeS001G035082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G035082F03LogH0 : Rat := ((474008905586647163135051160674370168514690084358278540718752077359193650212914531278015334758547576762302367848836 : Rat) / 473730792681472426793847491607908043352686341154527260162741415566374035072638825570573557214456140545539721138955)
def q11EdgeS001G035082F03LogH1 : Rat := ((7681228984816917700073509457848487472608460371660412086444131221627962273981370740133159001 : Rat) / 23019356926292870092546029574399334669362292675595536214829463279504964630334009339577601195)
def q11EdgeS001G035082F03LogH2 : Rat := ((223991184887452474201190665504515394740079104845043435787198745114656 : Rat) / 1118548343249361079957499515814256900143496287638297791909685854958155)
def q11EdgeS001G035082F03LogH3 : Rat := ((1555045194640982550039151956090595208741374205 : Rat) / 10870420057276385358668384726344572741037303599)
def q11EdgeS001G035082F03LogH4 : Rat := ((8396379357676272315644 : Rat) / 75458793747391959948153)
def q11EdgeS001G035082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082F03LogP1 : Rat := ((36206823898163630881 : Rat) / 20579671022015989076769)
def q11EdgeS001G035082F03LogP2 : Rat := ((1310934096792633023389309963341216836161 : Rat) / 423522859374404624363703301026411924975479361)
def q11EdgeS001G035082F03LogP3 : Rat := ((47464759984669059802787178754359160067197646390091057087841 : Rat) / 8715961116228787636032463759591612208910360682895826949945604064609)
def q11EdgeS001G035082F03LogP4 : Rat := ((1718548206133516528581490935480300860711299301158317886244060873365722717217921 : Rat) / 179371612412671715006852178501812997423602280589056126349320493087051672444161111736968321)
def q11EdgeS001G035082F03LogP5 : Rat := ((62223172259981243982832922956418384353897996603792931316445528566548974433533780780096140282218401 : Rat) / 3691408774141343585406603830710971766384568892113199429839543497919797675890692147303170575697060835419790034849)
def q11EdgeS001G035082F03LogP6 : Rat := ((2252903440402241206164919268636028871170427137724957688000166209411449562535316982355283623200093664481226083590041281 : Rat) / 75967978179612173735013373066960651214853473344407969055568742658170489000970779660222779002591636175911686416891525742887061846322881)
theorem q11EdgeS001G035082F03LogH6_exact : hsum (q11EdgeS001G035082F03LogY ^ 2) 6 0 = q11EdgeS001G035082F03LogH6 := by
  have hBridge1 : q11EdgeS001G035082F03LogY = N3.frac (6017210641) (143456164113) := rfl
  have hInt2 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6017210641 : Int) * (6017210641 : Int) * (20579671022015989076769 : Int) = (36206823898163630881 : Int) * 143456164113 * 143456164113 := rfl
  have hBridge6 : (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) = N3.frac (36206823898163630881) (20579671022015989076769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F03LogY ^ 2) = (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) := pow_two q11EdgeS001G035082F03LogY
  have hBridge8 : (q11EdgeS001G035082F03LogY ^ 2) = N3.frac (36206823898163630881) (20579671022015989076769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G035082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G035082F03LogH5_exact : hsum (q11EdgeS001G035082F03LogY ^ 2) 5 1 = q11EdgeS001G035082F03LogH5 := by
  have hBridge1 : q11EdgeS001G035082F03LogY = N3.frac (6017210641) (143456164113) := rfl
  have hInt2 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6017210641 : Int) * (6017210641 : Int) * (20579671022015989076769 : Int) = (36206823898163630881 : Int) * 143456164113 * 143456164113 := rfl
  have hBridge6 : (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) = N3.frac (36206823898163630881) (20579671022015989076769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F03LogY ^ 2) = (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) := pow_two q11EdgeS001G035082F03LogY
  have hBridge8 : (q11EdgeS001G035082F03LogY ^ 2) = N3.frac (36206823898163630881) (20579671022015989076769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36206823898163630881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 20579671022015989076769 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G035082F03LogY ^ 2) * q11EdgeS001G035082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082F03LogY ^ 2) * q11EdgeS001G035082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082F03LogY ^ 2) * q11EdgeS001G035082F03LogH6)) = q11EdgeS001G035082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F03LogY ^ 2) 5 0 q11EdgeS001G035082F03LogH6 q11EdgeS001G035082F03LogH5 q11EdgeS001G035082F03LogH6_exact hBridge32
theorem q11EdgeS001G035082F03LogH4_exact : hsum (q11EdgeS001G035082F03LogY ^ 2) 4 2 = q11EdgeS001G035082F03LogH4 := by
  have hBridge1 : q11EdgeS001G035082F03LogY = N3.frac (6017210641) (143456164113) := rfl
  have hInt2 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6017210641 : Int) * (6017210641 : Int) * (20579671022015989076769 : Int) = (36206823898163630881 : Int) * 143456164113 * 143456164113 := rfl
  have hBridge6 : (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) = N3.frac (36206823898163630881) (20579671022015989076769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F03LogY ^ 2) = (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) := pow_two q11EdgeS001G035082F03LogY
  have hBridge8 : (q11EdgeS001G035082F03LogY ^ 2) = N3.frac (36206823898163630881) (20579671022015989076769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F03LogH4 = N3.frac (8396379357676272315644) (75458793747391959948153) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (226376381242175879844459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36206823898163630881 : Int) * (1 : Int) * (226376381242175879844459 : Int) = (36206823898163630881 : Int) * 20579671022015989076769 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G035082F03LogY ^ 2) * q11EdgeS001G035082F03LogH5) = N3.frac (36206823898163630881) (226376381242175879844459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (226376381242175879844459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (75458793747391959948153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 226376381242175879844459 + (36206823898163630881 : Int) * 9) * (75458793747391959948153 : Int) = (8396379357676272315644 : Int) * 9 * 226376381242175879844459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082F03LogY ^ 2) * q11EdgeS001G035082F03LogH5)) = N3.frac (8396379357676272315644) (75458793747391959948153) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75458793747391959948153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75458793747391959948153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8396379357676272315644 : Int) * 75458793747391959948153 = (8396379357676272315644 : Int) * 75458793747391959948153 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082F03LogY ^ 2) * q11EdgeS001G035082F03LogH5)) = q11EdgeS001G035082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F03LogY ^ 2) 4 1 q11EdgeS001G035082F03LogH5 q11EdgeS001G035082F03LogH4 q11EdgeS001G035082F03LogH5_exact hBridge32
theorem q11EdgeS001G035082F03LogH3_exact : hsum (q11EdgeS001G035082F03LogY ^ 2) 3 3 = q11EdgeS001G035082F03LogH3 := by
  have hBridge1 : q11EdgeS001G035082F03LogY = N3.frac (6017210641) (143456164113) := rfl
  have hInt2 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6017210641 : Int) * (6017210641 : Int) * (20579671022015989076769 : Int) = (36206823898163630881 : Int) * 143456164113 * 143456164113 := rfl
  have hBridge6 : (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) = N3.frac (36206823898163630881) (20579671022015989076769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F03LogY ^ 2) = (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) := pow_two q11EdgeS001G035082F03LogY
  have hBridge8 : (q11EdgeS001G035082F03LogY ^ 2) = N3.frac (36206823898163630881) (20579671022015989076769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F03LogH3 = N3.frac (1555045194640982550039151956090595208741374205) (10870420057276385358668384726344572741037303599) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F03LogH4 = N3.frac (8396379357676272315644) (75458793747391959948153) := rfl
  have hInt19 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (75458793747391959948153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1552917151039483622666912103763510391576757657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36206823898163630881 : Int) * (8396379357676272315644 : Int) * (1552917151039483622666912103763510391576757657 : Int) = (304006228785561053177121761012116737802364 : Int) * 20579671022015989076769 * 75458793747391959948153 := rfl
  have hBridge23 : ((q11EdgeS001G035082F03LogY ^ 2) * q11EdgeS001G035082F03LogH4) = N3.frac (304006228785561053177121761012116737802364) (1552917151039483622666912103763510391576757657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1552917151039483622666912103763510391576757657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10870420057276385358668384726344572741037303599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1552917151039483622666912103763510391576757657 + (304006228785561053177121761012116737802364 : Int) * 7) * (10870420057276385358668384726344572741037303599 : Int) = (1555045194640982550039151956090595208741374205 : Int) * 7 * 1552917151039483622666912103763510391576757657 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082F03LogY ^ 2) * q11EdgeS001G035082F03LogH4)) = N3.frac (1555045194640982550039151956090595208741374205) (10870420057276385358668384726344572741037303599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10870420057276385358668384726344572741037303599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10870420057276385358668384726344572741037303599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1555045194640982550039151956090595208741374205 : Int) * 10870420057276385358668384726344572741037303599 = (1555045194640982550039151956090595208741374205 : Int) * 10870420057276385358668384726344572741037303599 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082F03LogY ^ 2) * q11EdgeS001G035082F03LogH4)) = q11EdgeS001G035082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F03LogY ^ 2) 3 2 q11EdgeS001G035082F03LogH4 q11EdgeS001G035082F03LogH3 q11EdgeS001G035082F03LogH4_exact hBridge32
theorem q11EdgeS001G035082F03LogH2_exact : hsum (q11EdgeS001G035082F03LogY ^ 2) 2 4 = q11EdgeS001G035082F03LogH2 := by
  have hBridge1 : q11EdgeS001G035082F03LogY = N3.frac (6017210641) (143456164113) := rfl
  have hInt2 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6017210641 : Int) * (6017210641 : Int) * (20579671022015989076769 : Int) = (36206823898163630881 : Int) * 143456164113 * 143456164113 := rfl
  have hBridge6 : (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) = N3.frac (36206823898163630881) (20579671022015989076769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F03LogY ^ 2) = (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) := pow_two q11EdgeS001G035082F03LogY
  have hBridge8 : (q11EdgeS001G035082F03LogY ^ 2) = N3.frac (36206823898163630881) (20579671022015989076769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F03LogH2 = N3.frac (223991184887452474201190665504515394740079104845043435787198745114656) (1118548343249361079957499515814256900143496287638297791909685854958155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F03LogH3 = N3.frac (1555045194640982550039151956090595208741374205) (10870420057276385358668384726344572741037303599) := rfl
  have hInt19 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10870420057276385358668384726344572741037303599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223709668649872215991499903162851380028699257527659558381937170991631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36206823898163630881 : Int) * (1555045194640982550039151956090595208741374205 : Int) * (223709668649872215991499903162851380028699257527659558381937170991631 : Int) = (56303247516051641938152468332802942275969463476775481052314824605 : Int) * 20579671022015989076769 * 10870420057276385358668384726344572741037303599 := rfl
  have hBridge23 : ((q11EdgeS001G035082F03LogY ^ 2) * q11EdgeS001G035082F03LogH3) = N3.frac (56303247516051641938152468332802942275969463476775481052314824605) (223709668649872215991499903162851380028699257527659558381937170991631) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (223709668649872215991499903162851380028699257527659558381937170991631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1118548343249361079957499515814256900143496287638297791909685854958155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 223709668649872215991499903162851380028699257527659558381937170991631 + (56303247516051641938152468332802942275969463476775481052314824605 : Int) * 5) * (1118548343249361079957499515814256900143496287638297791909685854958155 : Int) = (223991184887452474201190665504515394740079104845043435787198745114656 : Int) * 5 * 223709668649872215991499903162851380028699257527659558381937170991631 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082F03LogY ^ 2) * q11EdgeS001G035082F03LogH3)) = N3.frac (223991184887452474201190665504515394740079104845043435787198745114656) (1118548343249361079957499515814256900143496287638297791909685854958155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1118548343249361079957499515814256900143496287638297791909685854958155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1118548343249361079957499515814256900143496287638297791909685854958155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (223991184887452474201190665504515394740079104845043435787198745114656 : Int) * 1118548343249361079957499515814256900143496287638297791909685854958155 = (223991184887452474201190665504515394740079104845043435787198745114656 : Int) * 1118548343249361079957499515814256900143496287638297791909685854958155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082F03LogY ^ 2) * q11EdgeS001G035082F03LogH3)) = q11EdgeS001G035082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F03LogY ^ 2) 2 3 q11EdgeS001G035082F03LogH3 q11EdgeS001G035082F03LogH2 q11EdgeS001G035082F03LogH3_exact hBridge32
theorem q11EdgeS001G035082F03LogH1_exact : hsum (q11EdgeS001G035082F03LogY ^ 2) 1 5 = q11EdgeS001G035082F03LogH1 := by
  have hBridge1 : q11EdgeS001G035082F03LogY = N3.frac (6017210641) (143456164113) := rfl
  have hInt2 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6017210641 : Int) * (6017210641 : Int) * (20579671022015989076769 : Int) = (36206823898163630881 : Int) * 143456164113 * 143456164113 := rfl
  have hBridge6 : (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) = N3.frac (36206823898163630881) (20579671022015989076769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F03LogY ^ 2) = (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) := pow_two q11EdgeS001G035082F03LogY
  have hBridge8 : (q11EdgeS001G035082F03LogY ^ 2) = N3.frac (36206823898163630881) (20579671022015989076769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F03LogH1 = N3.frac (7681228984816917700073509457848487472608460371660412086444131221627962273981370740133159001) (23019356926292870092546029574399334669362292675595536214829463279504964630334009339577601195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F03LogH2 = N3.frac (223991184887452474201190665504515394740079104845043435787198745114656) (1118548343249361079957499515814256900143496287638297791909685854958155) := rfl
  have hInt19 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1118548343249361079957499515814256900143496287638297791909685854958155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23019356926292870092546029574399334669362292675595536214829463279504964630334009339577601195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36206823898163630881 : Int) * (223991184887452474201190665504515394740079104845043435787198745114656 : Int) * (23019356926292870092546029574399334669362292675595536214829463279504964630334009339577601195 : Int) = (8110009385961002558166266382042582821029479795233348167643461792974063870034293607291936 : Int) * 20579671022015989076769 * 1118548343249361079957499515814256900143496287638297791909685854958155 := rfl
  have hBridge23 : ((q11EdgeS001G035082F03LogY ^ 2) * q11EdgeS001G035082F03LogH2) = N3.frac (8110009385961002558166266382042582821029479795233348167643461792974063870034293607291936) (23019356926292870092546029574399334669362292675595536214829463279504964630334009339577601195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23019356926292870092546029574399334669362292675595536214829463279504964630334009339577601195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23019356926292870092546029574399334669362292675595536214829463279504964630334009339577601195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23019356926292870092546029574399334669362292675595536214829463279504964630334009339577601195 + (8110009385961002558166266382042582821029479795233348167643461792974063870034293607291936 : Int) * 3) * (23019356926292870092546029574399334669362292675595536214829463279504964630334009339577601195 : Int) = (7681228984816917700073509457848487472608460371660412086444131221627962273981370740133159001 : Int) * 3 * 23019356926292870092546029574399334669362292675595536214829463279504964630334009339577601195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082F03LogY ^ 2) * q11EdgeS001G035082F03LogH2)) = N3.frac (7681228984816917700073509457848487472608460371660412086444131221627962273981370740133159001) (23019356926292870092546029574399334669362292675595536214829463279504964630334009339577601195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23019356926292870092546029574399334669362292675595536214829463279504964630334009339577601195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23019356926292870092546029574399334669362292675595536214829463279504964630334009339577601195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7681228984816917700073509457848487472608460371660412086444131221627962273981370740133159001 : Int) * 23019356926292870092546029574399334669362292675595536214829463279504964630334009339577601195 = (7681228984816917700073509457848487472608460371660412086444131221627962273981370740133159001 : Int) * 23019356926292870092546029574399334669362292675595536214829463279504964630334009339577601195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082F03LogY ^ 2) * q11EdgeS001G035082F03LogH2)) = q11EdgeS001G035082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F03LogY ^ 2) 1 4 q11EdgeS001G035082F03LogH2 q11EdgeS001G035082F03LogH1 q11EdgeS001G035082F03LogH2_exact hBridge32
theorem q11EdgeS001G035082F03LogH0_exact : hsum (q11EdgeS001G035082F03LogY ^ 2) 0 6 = q11EdgeS001G035082F03LogH0 := by
  have hBridge1 : q11EdgeS001G035082F03LogY = N3.frac (6017210641) (143456164113) := rfl
  have hInt2 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6017210641 : Int) * (6017210641 : Int) * (20579671022015989076769 : Int) = (36206823898163630881 : Int) * 143456164113 * 143456164113 := rfl
  have hBridge6 : (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) = N3.frac (36206823898163630881) (20579671022015989076769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F03LogY ^ 2) = (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) := pow_two q11EdgeS001G035082F03LogY
  have hBridge8 : (q11EdgeS001G035082F03LogY ^ 2) = N3.frac (36206823898163630881) (20579671022015989076769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F03LogH0 = N3.frac (474008905586647163135051160674370168514690084358278540718752077359193650212914531278015334758547576762302367848836) (473730792681472426793847491607908043352686341154527260162741415566374035072638825570573557214456140545539721138955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F03LogH1 = N3.frac (7681228984816917700073509457848487472608460371660412086444131221627962273981370740133159001) (23019356926292870092546029574399334669362292675595536214829463279504964630334009339577601195) := rfl
  have hInt19 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23019356926292870092546029574399334669362292675595536214829463279504964630334009339577601195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (473730792681472426793847491607908043352686341154527260162741415566374035072638825570573557214456140545539721138955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36206823898163630881 : Int) * (7681228984816917700073509457848487472608460371660412086444131221627962273981370740133159001 : Int) * (473730792681472426793847491607908043352686341154527260162741415566374035072638825570573557214456140545539721138955 : Int) = (278112905174736341203669066462125162003743203751280556010661792819615140275705707441777544091436216762646709881 : Int) * 20579671022015989076769 * 23019356926292870092546029574399334669362292675595536214829463279504964630334009339577601195 := rfl
  have hBridge23 : ((q11EdgeS001G035082F03LogY ^ 2) * q11EdgeS001G035082F03LogH1) = N3.frac (278112905174736341203669066462125162003743203751280556010661792819615140275705707441777544091436216762646709881) (473730792681472426793847491607908043352686341154527260162741415566374035072638825570573557214456140545539721138955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (473730792681472426793847491607908043352686341154527260162741415566374035072638825570573557214456140545539721138955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (473730792681472426793847491607908043352686341154527260162741415566374035072638825570573557214456140545539721138955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 473730792681472426793847491607908043352686341154527260162741415566374035072638825570573557214456140545539721138955 + (278112905174736341203669066462125162003743203751280556010661792819615140275705707441777544091436216762646709881 : Int) * 1) * (473730792681472426793847491607908043352686341154527260162741415566374035072638825570573557214456140545539721138955 : Int) = (474008905586647163135051160674370168514690084358278540718752077359193650212914531278015334758547576762302367848836 : Int) * 1 * 473730792681472426793847491607908043352686341154527260162741415566374035072638825570573557214456140545539721138955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082F03LogY ^ 2) * q11EdgeS001G035082F03LogH1)) = N3.frac (474008905586647163135051160674370168514690084358278540718752077359193650212914531278015334758547576762302367848836) (473730792681472426793847491607908043352686341154527260162741415566374035072638825570573557214456140545539721138955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (473730792681472426793847491607908043352686341154527260162741415566374035072638825570573557214456140545539721138955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (473730792681472426793847491607908043352686341154527260162741415566374035072638825570573557214456140545539721138955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (474008905586647163135051160674370168514690084358278540718752077359193650212914531278015334758547576762302367848836 : Int) * 473730792681472426793847491607908043352686341154527260162741415566374035072638825570573557214456140545539721138955 = (474008905586647163135051160674370168514690084358278540718752077359193650212914531278015334758547576762302367848836 : Int) * 473730792681472426793847491607908043352686341154527260162741415566374035072638825570573557214456140545539721138955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082F03LogY ^ 2) * q11EdgeS001G035082F03LogH1)) = q11EdgeS001G035082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F03LogY ^ 2) 0 5 q11EdgeS001G035082F03LogH1 q11EdgeS001G035082F03LogH0 q11EdgeS001G035082F03LogH1_exact hBridge32
theorem q11EdgeS001G035082F03LogP0_exact : (q11EdgeS001G035082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G035082F03LogP0 := by
  have hBridge1 : q11EdgeS001G035082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G035082F03LogP1_exact : (q11EdgeS001G035082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G035082F03LogP1 := by
  have hBridge1 : q11EdgeS001G035082F03LogP1 = N3.frac (36206823898163630881) (20579671022015989076769) := rfl
  have hBridge2 : q11EdgeS001G035082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082F03LogY = N3.frac (6017210641) (143456164113) := rfl
  have hInt4 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6017210641 : Int) * (6017210641 : Int) * (20579671022015989076769 : Int) = (36206823898163630881 : Int) * 143456164113 * 143456164113 := rfl
  have hBridge8 : (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) = N3.frac (36206823898163630881) (20579671022015989076769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F03LogY ^ 2) = (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) := pow_two q11EdgeS001G035082F03LogY
  have hBridge10 : (q11EdgeS001G035082F03LogY ^ 2) = N3.frac (36206823898163630881) (20579671022015989076769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (36206823898163630881 : Int) * (20579671022015989076769 : Int) = (36206823898163630881 : Int) * 1 * 20579671022015989076769 := rfl
  have hBridge15 : (q11EdgeS001G035082F03LogP0 * (q11EdgeS001G035082F03LogY ^ 2)) = N3.frac (36206823898163630881) (20579671022015989076769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36206823898163630881 : Int) * 20579671022015989076769 = (36206823898163630881 : Int) * 20579671022015989076769 := rfl
  have hBridge19 : (q11EdgeS001G035082F03LogP0 * (q11EdgeS001G035082F03LogY ^ 2)) = q11EdgeS001G035082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F03LogY ^ 2) 0 q11EdgeS001G035082F03LogP0 q11EdgeS001G035082F03LogP1 q11EdgeS001G035082F03LogP0_exact hBridge19
theorem q11EdgeS001G035082F03LogP2_exact : (q11EdgeS001G035082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G035082F03LogP2 := by
  have hBridge1 : q11EdgeS001G035082F03LogP2 = N3.frac (1310934096792633023389309963341216836161) (423522859374404624363703301026411924975479361) := rfl
  have hBridge2 : q11EdgeS001G035082F03LogP1 = N3.frac (36206823898163630881) (20579671022015989076769) := rfl
  have hBridge3 : q11EdgeS001G035082F03LogY = N3.frac (6017210641) (143456164113) := rfl
  have hInt4 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6017210641 : Int) * (6017210641 : Int) * (20579671022015989076769 : Int) = (36206823898163630881 : Int) * 143456164113 * 143456164113 := rfl
  have hBridge8 : (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) = N3.frac (36206823898163630881) (20579671022015989076769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F03LogY ^ 2) = (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) := pow_two q11EdgeS001G035082F03LogY
  have hBridge10 : (q11EdgeS001G035082F03LogY ^ 2) = N3.frac (36206823898163630881) (20579671022015989076769) := hBridge9.trans hBridge8
  have hInt11 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (423522859374404624363703301026411924975479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36206823898163630881 : Int) * (36206823898163630881 : Int) * (423522859374404624363703301026411924975479361 : Int) = (1310934096792633023389309963341216836161 : Int) * 20579671022015989076769 * 20579671022015989076769 := rfl
  have hBridge15 : (q11EdgeS001G035082F03LogP1 * (q11EdgeS001G035082F03LogY ^ 2)) = N3.frac (1310934096792633023389309963341216836161) (423522859374404624363703301026411924975479361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (423522859374404624363703301026411924975479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (423522859374404624363703301026411924975479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1310934096792633023389309963341216836161 : Int) * 423522859374404624363703301026411924975479361 = (1310934096792633023389309963341216836161 : Int) * 423522859374404624363703301026411924975479361 := rfl
  have hBridge19 : (q11EdgeS001G035082F03LogP1 * (q11EdgeS001G035082F03LogY ^ 2)) = q11EdgeS001G035082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F03LogY ^ 2) 1 q11EdgeS001G035082F03LogP1 q11EdgeS001G035082F03LogP2 q11EdgeS001G035082F03LogP1_exact hBridge19
theorem q11EdgeS001G035082F03LogP3_exact : (q11EdgeS001G035082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G035082F03LogP3 := by
  have hBridge1 : q11EdgeS001G035082F03LogP3 = N3.frac (47464759984669059802787178754359160067197646390091057087841) (8715961116228787636032463759591612208910360682895826949945604064609) := rfl
  have hBridge2 : q11EdgeS001G035082F03LogP2 = N3.frac (1310934096792633023389309963341216836161) (423522859374404624363703301026411924975479361) := rfl
  have hBridge3 : q11EdgeS001G035082F03LogY = N3.frac (6017210641) (143456164113) := rfl
  have hInt4 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6017210641 : Int) * (6017210641 : Int) * (20579671022015989076769 : Int) = (36206823898163630881 : Int) * 143456164113 * 143456164113 := rfl
  have hBridge8 : (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) = N3.frac (36206823898163630881) (20579671022015989076769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F03LogY ^ 2) = (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) := pow_two q11EdgeS001G035082F03LogY
  have hBridge10 : (q11EdgeS001G035082F03LogY ^ 2) = N3.frac (36206823898163630881) (20579671022015989076769) := hBridge9.trans hBridge8
  have hInt11 : (423522859374404624363703301026411924975479361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8715961116228787636032463759591612208910360682895826949945604064609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1310934096792633023389309963341216836161 : Int) * (36206823898163630881 : Int) * (8715961116228787636032463759591612208910360682895826949945604064609 : Int) = (47464759984669059802787178754359160067197646390091057087841 : Int) * 423522859374404624363703301026411924975479361 * 20579671022015989076769 := rfl
  have hBridge15 : (q11EdgeS001G035082F03LogP2 * (q11EdgeS001G035082F03LogY ^ 2)) = N3.frac (47464759984669059802787178754359160067197646390091057087841) (8715961116228787636032463759591612208910360682895826949945604064609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8715961116228787636032463759591612208910360682895826949945604064609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8715961116228787636032463759591612208910360682895826949945604064609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47464759984669059802787178754359160067197646390091057087841 : Int) * 8715961116228787636032463759591612208910360682895826949945604064609 = (47464759984669059802787178754359160067197646390091057087841 : Int) * 8715961116228787636032463759591612208910360682895826949945604064609 := rfl
  have hBridge19 : (q11EdgeS001G035082F03LogP2 * (q11EdgeS001G035082F03LogY ^ 2)) = q11EdgeS001G035082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F03LogY ^ 2) 2 q11EdgeS001G035082F03LogP2 q11EdgeS001G035082F03LogP3 q11EdgeS001G035082F03LogP2_exact hBridge19
theorem q11EdgeS001G035082F03LogP4_exact : (q11EdgeS001G035082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G035082F03LogP4 := by
  have hBridge1 : q11EdgeS001G035082F03LogP4 = N3.frac (1718548206133516528581490935480300860711299301158317886244060873365722717217921) (179371612412671715006852178501812997423602280589056126349320493087051672444161111736968321) := rfl
  have hBridge2 : q11EdgeS001G035082F03LogP3 = N3.frac (47464759984669059802787178754359160067197646390091057087841) (8715961116228787636032463759591612208910360682895826949945604064609) := rfl
  have hBridge3 : q11EdgeS001G035082F03LogY = N3.frac (6017210641) (143456164113) := rfl
  have hInt4 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6017210641 : Int) * (6017210641 : Int) * (20579671022015989076769 : Int) = (36206823898163630881 : Int) * 143456164113 * 143456164113 := rfl
  have hBridge8 : (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) = N3.frac (36206823898163630881) (20579671022015989076769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F03LogY ^ 2) = (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) := pow_two q11EdgeS001G035082F03LogY
  have hBridge10 : (q11EdgeS001G035082F03LogY ^ 2) = N3.frac (36206823898163630881) (20579671022015989076769) := hBridge9.trans hBridge8
  have hInt11 : (8715961116228787636032463759591612208910360682895826949945604064609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (179371612412671715006852178501812997423602280589056126349320493087051672444161111736968321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47464759984669059802787178754359160067197646390091057087841 : Int) * (36206823898163630881 : Int) * (179371612412671715006852178501812997423602280589056126349320493087051672444161111736968321 : Int) = (1718548206133516528581490935480300860711299301158317886244060873365722717217921 : Int) * 8715961116228787636032463759591612208910360682895826949945604064609 * 20579671022015989076769 := rfl
  have hBridge15 : (q11EdgeS001G035082F03LogP3 * (q11EdgeS001G035082F03LogY ^ 2)) = N3.frac (1718548206133516528581490935480300860711299301158317886244060873365722717217921) (179371612412671715006852178501812997423602280589056126349320493087051672444161111736968321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (179371612412671715006852178501812997423602280589056126349320493087051672444161111736968321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (179371612412671715006852178501812997423602280589056126349320493087051672444161111736968321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1718548206133516528581490935480300860711299301158317886244060873365722717217921 : Int) * 179371612412671715006852178501812997423602280589056126349320493087051672444161111736968321 = (1718548206133516528581490935480300860711299301158317886244060873365722717217921 : Int) * 179371612412671715006852178501812997423602280589056126349320493087051672444161111736968321 := rfl
  have hBridge19 : (q11EdgeS001G035082F03LogP3 * (q11EdgeS001G035082F03LogY ^ 2)) = q11EdgeS001G035082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F03LogY ^ 2) 3 q11EdgeS001G035082F03LogP3 q11EdgeS001G035082F03LogP4 q11EdgeS001G035082F03LogP3_exact hBridge19
theorem q11EdgeS001G035082F03LogP5_exact : (q11EdgeS001G035082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G035082F03LogP5 := by
  have hBridge1 : q11EdgeS001G035082F03LogP5 = N3.frac (62223172259981243982832922956418384353897996603792931316445528566548974433533780780096140282218401) (3691408774141343585406603830710971766384568892113199429839543497919797675890692147303170575697060835419790034849) := rfl
  have hBridge2 : q11EdgeS001G035082F03LogP4 = N3.frac (1718548206133516528581490935480300860711299301158317886244060873365722717217921) (179371612412671715006852178501812997423602280589056126349320493087051672444161111736968321) := rfl
  have hBridge3 : q11EdgeS001G035082F03LogY = N3.frac (6017210641) (143456164113) := rfl
  have hInt4 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6017210641 : Int) * (6017210641 : Int) * (20579671022015989076769 : Int) = (36206823898163630881 : Int) * 143456164113 * 143456164113 := rfl
  have hBridge8 : (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) = N3.frac (36206823898163630881) (20579671022015989076769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F03LogY ^ 2) = (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) := pow_two q11EdgeS001G035082F03LogY
  have hBridge10 : (q11EdgeS001G035082F03LogY ^ 2) = N3.frac (36206823898163630881) (20579671022015989076769) := hBridge9.trans hBridge8
  have hInt11 : (179371612412671715006852178501812997423602280589056126349320493087051672444161111736968321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3691408774141343585406603830710971766384568892113199429839543497919797675890692147303170575697060835419790034849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1718548206133516528581490935480300860711299301158317886244060873365722717217921 : Int) * (36206823898163630881 : Int) * (3691408774141343585406603830710971766384568892113199429839543497919797675890692147303170575697060835419790034849 : Int) = (62223172259981243982832922956418384353897996603792931316445528566548974433533780780096140282218401 : Int) * 179371612412671715006852178501812997423602280589056126349320493087051672444161111736968321 * 20579671022015989076769 := rfl
  have hBridge15 : (q11EdgeS001G035082F03LogP4 * (q11EdgeS001G035082F03LogY ^ 2)) = N3.frac (62223172259981243982832922956418384353897996603792931316445528566548974433533780780096140282218401) (3691408774141343585406603830710971766384568892113199429839543497919797675890692147303170575697060835419790034849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3691408774141343585406603830710971766384568892113199429839543497919797675890692147303170575697060835419790034849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3691408774141343585406603830710971766384568892113199429839543497919797675890692147303170575697060835419790034849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62223172259981243982832922956418384353897996603792931316445528566548974433533780780096140282218401 : Int) * 3691408774141343585406603830710971766384568892113199429839543497919797675890692147303170575697060835419790034849 = (62223172259981243982832922956418384353897996603792931316445528566548974433533780780096140282218401 : Int) * 3691408774141343585406603830710971766384568892113199429839543497919797675890692147303170575697060835419790034849 := rfl
  have hBridge19 : (q11EdgeS001G035082F03LogP4 * (q11EdgeS001G035082F03LogY ^ 2)) = q11EdgeS001G035082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F03LogY ^ 2) 4 q11EdgeS001G035082F03LogP4 q11EdgeS001G035082F03LogP5 q11EdgeS001G035082F03LogP4_exact hBridge19
theorem q11EdgeS001G035082F03LogP6_exact : (q11EdgeS001G035082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G035082F03LogP6 := by
  have hBridge1 : q11EdgeS001G035082F03LogP6 = N3.frac (2252903440402241206164919268636028871170427137724957688000166209411449562535316982355283623200093664481226083590041281) (75967978179612173735013373066960651214853473344407969055568742658170489000970779660222779002591636175911686416891525742887061846322881) := rfl
  have hBridge2 : q11EdgeS001G035082F03LogP5 = N3.frac (62223172259981243982832922956418384353897996603792931316445528566548974433533780780096140282218401) (3691408774141343585406603830710971766384568892113199429839543497919797675890692147303170575697060835419790034849) := rfl
  have hBridge3 : q11EdgeS001G035082F03LogY = N3.frac (6017210641) (143456164113) := rfl
  have hInt4 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6017210641 : Int) * (6017210641 : Int) * (20579671022015989076769 : Int) = (36206823898163630881 : Int) * 143456164113 * 143456164113 := rfl
  have hBridge8 : (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) = N3.frac (36206823898163630881) (20579671022015989076769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F03LogY ^ 2) = (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) := pow_two q11EdgeS001G035082F03LogY
  have hBridge10 : (q11EdgeS001G035082F03LogY ^ 2) = N3.frac (36206823898163630881) (20579671022015989076769) := hBridge9.trans hBridge8
  have hInt11 : (3691408774141343585406603830710971766384568892113199429839543497919797675890692147303170575697060835419790034849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (75967978179612173735013373066960651214853473344407969055568742658170489000970779660222779002591636175911686416891525742887061846322881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62223172259981243982832922956418384353897996603792931316445528566548974433533780780096140282218401 : Int) * (36206823898163630881 : Int) * (75967978179612173735013373066960651214853473344407969055568742658170489000970779660222779002591636175911686416891525742887061846322881 : Int) = (2252903440402241206164919268636028871170427137724957688000166209411449562535316982355283623200093664481226083590041281 : Int) * 3691408774141343585406603830710971766384568892113199429839543497919797675890692147303170575697060835419790034849 * 20579671022015989076769 := rfl
  have hBridge15 : (q11EdgeS001G035082F03LogP5 * (q11EdgeS001G035082F03LogY ^ 2)) = N3.frac (2252903440402241206164919268636028871170427137724957688000166209411449562535316982355283623200093664481226083590041281) (75967978179612173735013373066960651214853473344407969055568742658170489000970779660222779002591636175911686416891525742887061846322881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75967978179612173735013373066960651214853473344407969055568742658170489000970779660222779002591636175911686416891525742887061846322881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (75967978179612173735013373066960651214853473344407969055568742658170489000970779660222779002591636175911686416891525742887061846322881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2252903440402241206164919268636028871170427137724957688000166209411449562535316982355283623200093664481226083590041281 : Int) * 75967978179612173735013373066960651214853473344407969055568742658170489000970779660222779002591636175911686416891525742887061846322881 = (2252903440402241206164919268636028871170427137724957688000166209411449562535316982355283623200093664481226083590041281 : Int) * 75967978179612173735013373066960651214853473344407969055568742658170489000970779660222779002591636175911686416891525742887061846322881 := rfl
  have hBridge19 : (q11EdgeS001G035082F03LogP5 * (q11EdgeS001G035082F03LogY ^ 2)) = q11EdgeS001G035082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F03LogY ^ 2) 5 q11EdgeS001G035082F03LogP5 q11EdgeS001G035082F03LogP6 q11EdgeS001G035082F03LogP5_exact hBridge19
def q11EdgeS001G035082F03LogPositive : QI := ⟨((3902908212425 : Rat) / 1099511627776), ((3902908212427 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G035082F03LogPositive_exact : logPos q11EdgeS001G035082F03LogArgument q11EdgeS001G035082F03LogK = q11EdgeS001G035082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G035082F03LogArgument q11EdgeS001G035082F03LogK q11EdgeS001G035082F03LogDown q11EdgeS001G035082F03LogUp q11EdgeS001G035082F03LogY q11EdgeS001G035082F03LogH0 q11EdgeS001G035082F03LogP6 q11EdgeS001G035082F03LogPositive
    q11EdgeS001G035082F03LogDown_exact q11EdgeS001G035082F03LogUp_exact q11EdgeS001G035082F03LogY_exact q11EdgeS001G035082F03LogH0_exact q11EdgeS001G035082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F03LogDown = N3.frac (74736687377) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G035082F03LogUp = N3.frac (1195786998033) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G035082F03LogY = N3.frac (6017210641) (143456164113) := rfl
  have hBridge7 : q11EdgeS001G035082F03LogH0 = N3.frac (474008905586647163135051160674370168514690084358278540718752077359193650212914531278015334758547576762302367848836) (473730792681472426793847491607908043352686341154527260162741415566374035072638825570573557214456140545539721138955) := rfl
  have hBridge8 : q11EdgeS001G035082F03LogP6 = N3.frac (2252903440402241206164919268636028871170427137724957688000166209411449562535316982355283623200093664481226083590041281) (75967978179612173735013373066960651214853473344407969055568742658170489000970779660222779002591636175911686416891525742887061846322881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (74736687377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74736687376 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G035082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (143456164113 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143456164112 rfl
  have hInt15 : (0 : Int) * 143456164113 ≤ (6017210641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6017210641 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G035082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (473730792681472426793847491607908043352686341154527260162741415566374035072638825570573557214456140545539721138955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (67959602340294887792622564174797446515815690496077368526838479599471686419722493237027781087295215234141539585870183757321915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6017210641 : Int) * (474008905586647163135051160674370168514690084358278540718752077359193650212914531278015334758547576762302367848836 : Int) * (67959602340294887792622564174797446515815690496077368526838479599471686419722493237027781087295215234141539585870183757321915 : Int) = (2852211430624737657528692764089220913959556340417821291654826788126595211240781233229601201670309644598890135479512258663876 : Int) * 143456164113 * 473730792681472426793847491607908043352686341154527260162741415566374035072638825570573557214456140545539721138955 := rfl
  have hBridge21 : (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogH0) = N3.frac (2852211430624737657528692764089220913959556340417821291654826788126595211240781233229601201670309644598890135479512258663876) (67959602340294887792622564174797446515815690496077368526838479599471686419722493237027781087295215234141539585870183757321915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (67959602340294887792622564174797446515815690496077368526838479599471686419722493237027781087295215234141539585870183757321915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (67959602340294887792622564174797446515815690496077368526838479599471686419722493237027781087295215234141539585870183757321915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2852211430624737657528692764089220913959556340417821291654826788126595211240781233229601201670309644598890135479512258663876 : Int) * (67959602340294887792622564174797446515815690496077368526838479599471686419722493237027781087295215234141539585870183757321915 : Int) = (5704422861249475315057385528178441827919112680835642583309653576253190422481562466459202403340619289197780270959024517327752 : Int) * 1 * 67959602340294887792622564174797446515815690496077368526838479599471686419722493237027781087295215234141539585870183757321915 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogH0)) = N3.frac (5704422861249475315057385528178441827919112680835642583309653576253190422481562466459202403340619289197780270959024517327752) (67959602340294887792622564174797446515815690496077368526838479599471686419722493237027781087295215234141539585870183757321915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (75967978179612173735013373066960651214853473344407969055568742658170489000970779660222779002591636175911686416891525742887061846322881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10898074745067246986022746620943601318791372695343460579660695163323569530456725583254481362736716211572774624016183652290570586650476002322969553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6017210641 : Int) * (2252903440402241206164919268636028871170427137724957688000166209411449562535316982355283623200093664481226083590041281 : Int) * (10898074745067246986022746620943601318791372695343460579660695163323569530456725583254481362736716211572774624016183652290570586650476002322969553 : Int) = (13556194554733875105984227024142650479589912297633787931509358125039208654922304284536221860092638070113117334904751877662471121 : Int) * 143456164113 * 75967978179612173735013373066960651214853473344407969055568742658170489000970779660222779002591636175911686416891525742887061846322881 := rfl
  have hBridge31 : (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogP6) = N3.frac (13556194554733875105984227024142650479589912297633787931509358125039208654922304284536221860092638070113117334904751877662471121) (10898074745067246986022746620943601318791372695343460579660695163323569530456725583254481362736716211572774624016183652290570586650476002322969553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (143456164113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (6017210641 : Int) * (6017210641 : Int) * (20579671022015989076769 : Int) = (36206823898163630881 : Int) * 143456164113 * 143456164113 := rfl
  have hBridge36 : (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) = N3.frac (36206823898163630881) (20579671022015989076769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G035082F03LogY ^ 2) = (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogY) := pow_two q11EdgeS001G035082F03LogY
  have hBridge38 : (q11EdgeS001G035082F03LogY ^ 2) = N3.frac (36206823898163630881) (20579671022015989076769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 20579671022015989076769 - (36206823898163630881 : Int) * 1) * (20579671022015989076769 : Int) = (20543464198117825445888 : Int) * 1 * 20579671022015989076769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G035082F03LogY ^ 2)) = N3.frac (20543464198117825445888) (20579671022015989076769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (10898074745067246986022746620943601318791372695343460579660695163323569530456725583254481362736716211572774624016183652290570586650476002322969553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (20579671022015989076769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10878901228022122679830794616484270946235830252316551393864040734873665542067653901390746486606025685177231568315133952598689650096026907685421056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20543464198117825445888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13556194554733875105984227024142650479589912297633787931509358125039208654922304284536221860092638070113117334904751877662471121 : Int) * 20579671022015989076769 * (10878901228022122679830794616484270946235830252316551393864040734873665542067653901390746486606025685177231568315133952598689650096026907685421056 : Int) = (13556194554733875105984227024142650479589912297633787931509358125039208654922304284536221860092638070113117334904751877662471121 : Int) * 10898074745067246986022746620943601318791372695343460579660695163323569530456725583254481362736716211572774624016183652290570586650476002322969553 * (20543464198117825445888 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogP6) / ((1 : Rat) - (q11EdgeS001G035082F03LogY ^ 2))) = N3.frac (13556194554733875105984227024142650479589912297633787931509358125039208654922304284536221860092638070113117334904751877662471121) (10878901228022122679830794616484270946235830252316551393864040734873665542067653901390746486606025685177231568315133952598689650096026907685421056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10878901228022122679830794616484270946235830252316551393864040734873665542067653901390746486606025685177231568315133952598689650096026907685421056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5439450614011061339915397308242135473117915126158275696932020367436832771033826950695373243303012842588615784157566976299344825048013453842710528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (13556194554733875105984227024142650479589912297633787931509358125039208654922304284536221860092638070113117334904751877662471121 : Int) * (5439450614011061339915397308242135473117915126158275696932020367436832771033826950695373243303012842588615784157566976299344825048013453842710528 : Int) = (13556194554733875105984227024142650479589912297633787931509358125039208654922304284536221860092638070113117334904751877662471121 : Int) * 1 * 10878901228022122679830794616484270946235830252316551393864040734873665542067653901390746486606025685177231568315133952598689650096026907685421056 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogP6) / ((1 : Rat) - (q11EdgeS001G035082F03LogY ^ 2)))) = N3.frac (13556194554733875105984227024142650479589912297633787931509358125039208654922304284536221860092638070113117334904751877662471121) (5439450614011061339915397308242135473117915126158275696932020367436832771033826950695373243303012842588615784157566976299344825048013453842710528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G035082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G035082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G035082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G035082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1195786998033 : Int) * 68719476736 - (74736687377 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS001G035082F03LogUp - q11EdgeS001G035082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1195786998032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (74736687377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1195786998032 : Int) = (1 : Int) * 1099511627776 * (74736687377 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G035082F03LogUp - q11EdgeS001G035082F03LogDown) / q11EdgeS001G035082F03LogDown) = N3.frac (1) (1195786998032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (67959602340294887792622564174797446515815690496077368526838479599471686419722493237027781087295215234141539585870183757321915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (5439450614011061339915397308242135473117915126158275696932020367436832771033826950695373243303012842588615784157566976299344825048013453842710528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (190380771490387146897038905788474741559127029415539649392620712860289146986183943274338063515605449490601552445514844170477068876680470884494868480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((5704422861249475315057385528178441827919112680835642583309653576253190422481562466459202403340619289197780270959024517327752 : Int) * 5439450614011061339915397308242135473117915126158275696932020367436832771033826950695373243303012842588615784157566976299344825048013453842710528 - (13556194554733875105984227024142650479589912297633787931509358125039208654922304284536221860092638070113117334904751877662471121 : Int) * 67959602340294887792622564174797446515815690496077368526838479599471686419722493237027781087295215234141539585870183757321915) * (190380771490387146897038905788474741559127029415539649392620712860289146986183943274338063515605449490601552445514844170477068876680470884494868480 : Int) = (15980264566500469141214089234235256596567569358936114580448007111639450653571100007452696386501129386848224463940745915900779691736579149309422189 : Int) * 67959602340294887792622564174797446515815690496077368526838479599471686419722493237027781087295215234141539585870183757321915 * 5439450614011061339915397308242135473117915126158275696932020367436832771033826950695373243303012842588615784157566976299344825048013453842710528 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogP6) / ((1 : Rat) - (q11EdgeS001G035082F03LogY ^ 2))))) = N3.frac (15980264566500469141214089234235256596567569358936114580448007111639450653571100007452696386501129386848224463940745915900779691736579149309422189) (190380771490387146897038905788474741559127029415539649392620712860289146986183943274338063515605449490601552445514844170477068876680470884494868480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G035082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (190380771490387146897038905788474741559127029415539649392620712860289146986183943274338063515605449490601552445514844170477068876680470884494868480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3631225042159789026203897586602682906324902141867440212109007127004416408275297990309487600624188413440733956251427539262334229978188913049600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((15980264566500469141214089234235256596567569358936114580448007111639450653571100007452696386501129386848224463940745915900779691736579149309422189 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 190380771490387146897038905788474741559127029415539649392620712860289146986183943274338063515605449490601552445514844170477068876680470884494868480) * (3631225042159789026203897586602682906324902141867440212109007127004416408275297990309487600624188413440733956251427539262334229978188913049600000000000000000000 : Int) = (12889666357487598591556843657950999877459127339149482017256333446331953766619762110199327040732329585601695985519897306981099885729644109075324548191320915106041 : Int) * 190380771490387146897038905788474741559127029415539649392620712860289146986183943274338063515605449490601552445514844170477068876680470884494868480 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogP6) / ((1 : Rat) - (q11EdgeS001G035082F03LogY ^ 2))))) + ((q11EdgeS001G035082F03LogK : Rat) * L2.lo)) = N3.frac (12889666357487598591556843657950999877459127339149482017256333446331953766619762110199327040732329585601695985519897306981099885729644109075324548191320915106041) (3631225042159789026203897586602682906324902141867440212109007127004416408275297990309487600624188413440733956251427539262334229978188913049600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (67959602340294887792622564174797446515815690496077368526838479599471686419722493237027781087295215234141539585870183757321915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (5439450614011061339915397308242135473117915126158275696932020367436832771033826950695373243303012842588615784157566976299344825048013453842710528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (190380771490387146897038905788474741559127029415539649392620712860289146986183943274338063515605449490601552445514844170477068876680470884494868480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((5704422861249475315057385528178441827919112680835642583309653576253190422481562466459202403340619289197780270959024517327752 : Int) * 5439450614011061339915397308242135473117915126158275696932020367436832771033826950695373243303012842588615784157566976299344825048013453842710528 + (13556194554733875105984227024142650479589912297633787931509358125039208654922304284536221860092638070113117334904751877662471121 : Int) * 67959602340294887792622564174797446515815690496077368526838479599471686419722493237027781087295215234141539585870183757321915) * (190380771490387146897038905788474741559127029415539649392620712860289146986183943274338063515605449490601552445514844170477068876680470884494868480 : Int) = (15980264566500470090147708065606514015463461048921648151741867946004605859226168760197302231062429304383754670425410823818993135069210585682400659 : Int) * 67959602340294887792622564174797446515815690496077368526838479599471686419722493237027781087295215234141539585870183757321915 * 5439450614011061339915397308242135473117915126158275696932020367436832771033826950695373243303012842588615784157566976299344825048013453842710528 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogP6) / ((1 : Rat) - (q11EdgeS001G035082F03LogY ^ 2))))) = N3.frac (15980264566500470090147708065606514015463461048921648151741867946004605859226168760197302231062429304383754670425410823818993135069210585682400659) (190380771490387146897038905788474741559127029415539649392620712860289146986183943274338063515605449490601552445514844170477068876680470884494868480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (190380771490387146897038905788474741559127029415539649392620712860289146986183943274338063515605449490601552445514844170477068876680470884494868480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1195786998032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (190380771490387146897038905788474741559127029415539649392620712860289146986183943274338063515605449490601552445514844170477068876680470884494868480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((15980264566500470090147708065606514015463461048921648151741867946004605859226168760197302231062429304383754670425410823818993135069210585682400659 : Int) * 1195786998032 + (1 : Int) * 190380771490387146897038905788474741559127029415539649392620712860289146986183943274338063515605449490601552445514844170477068876680470884494868480) * (190380771490387146897038905788474741559127029415539649392620712860289146986183943274338063515605449490601552445514844170477068876680470884494868480 : Int) = (15980264566659679691693561668914861402664779009036050444893309935518339114582947344952216106252583211300143908895184766631575947581505872301905299 : Int) * 190380771490387146897038905788474741559127029415539649392620712860289146986183943274338063515605449490601552445514844170477068876680470884494868480 * 1195786998032 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogP6) / ((1 : Rat) - (q11EdgeS001G035082F03LogY ^ 2))))) + ((q11EdgeS001G035082F03LogUp - q11EdgeS001G035082F03LogDown) / q11EdgeS001G035082F03LogDown)) = N3.frac (15980264566659679691693561668914861402664779009036050444893309935518339114582947344952216106252583211300143908895184766631575947581505872301905299) (190380771490387146897038905788474741559127029415539649392620712860289146986183943274338063515605449490601552445514844170477068876680470884494868480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G035082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (190380771490387146897038905788474741559127029415539649392620712860289146986183943274338063515605449490601552445514844170477068876680470884494868480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3631225042159789026203897586602682906324902141867440212109007127004416408275297990309487600624188413440733956251427539262334229978188913049600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((15980264566659679691693561668914861402664779009036050444893309935518339114582947344952216106252583211300143908895184766631575947581505872301905299 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 190380771490387146897038905788474741559127029415539649392620712860289146986183943274338063515605449490601552445514844170477068876680470884494868480) * (3631225042159789026203897586602682906324902141867440212109007127004416408275297990309487600624188413440733956251427539262334229978188913049600000000000000000000 : Int) = (12889666357490635291832863255808123071974019996983388373538394793739420401522238438129795894772139261597019352877770576981248735561654396242775805026941840140039 : Int) * 190380771490387146897038905788474741559127029415539649392620712860289146986183943274338063515605449490601552445514844170477068876680470884494868480 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogP6) / ((1 : Rat) - (q11EdgeS001G035082F03LogY ^ 2))))) + ((q11EdgeS001G035082F03LogUp - q11EdgeS001G035082F03LogDown) / q11EdgeS001G035082F03LogDown)) + ((q11EdgeS001G035082F03LogK : Rat) * L2.hi)) = N3.frac (12889666357490635291832863255808123071974019996983388373538394793739420401522238438129795894772139261597019352877770576981248735561654396242775805026941840140039) (3631225042159789026203897586602682906324902141867440212109007127004416408275297990309487600624188413440733956251427539262334229978188913049600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3631225042159789026203897586602682906324902141867440212109007127004416408275297990309487600624188413440733956251427539262334229978188913049600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3902908212425 : Int) * 3631225042159789026203897586602682906324902141867440212109007127004416408275297990309487600624188413440733956251427539262334229978188913049600000000000000000000 ≤ (12889666357487598591556843657950999877459127339149482017256333446331953766619762110199327040732329585601695985519897306981099885729644109075324548191320915106041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1976803659364727091197269478234086797805754627823463723486633276386794392153542505523242855072476552009602518374511168386450457211296816051016043837047560994816 rfl
  have hInt114 : (12889666357487598591556843657950999877459127339149482017256333446331953766619762110199327040732329585601695985519897306981099885729644109075324548191320915106041 : Int) * 1099511627776 < ((3902908212425 : Int)+1) * 3631225042159789026203897586602682906324902141867440212109007127004416408275297990309487600624188413440733956251427539262334229978188913049600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1654421382795061935006628108368596108519147514043976488622373850617622016121755484786244745551711861431131437876916370875883772766892096998583956162952439005183 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogP6) / ((1 : Rat) - (q11EdgeS001G035082F03LogY ^ 2))))) + ((q11EdgeS001G035082F03LogK : Rat) * L2.lo))) = N3.frac (3902908212425) 1099511627776 := root129_rdn_cert (3902908212425 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3631225042159789026203897586602682906324902141867440212109007127004416408275297990309487600624188413440733956251427539262334229978188913049600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3902908212427 : Int)-1) * 3631225042159789026203897586602682906324902141867440212109007127004416408275297990309487600624188413440733956251427539262334229978188913049600000000000000000000 < (12889666357490635291832863255808123071974019996983388373538394793739420401522238438129795894772139261597019352877770576981248735561654396242775805026941840140039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1684465880759074602955816969266104780350228526398298988053103427413220320015227567394245613301436745713731989506693270211931221094643591472026187655056682123263 rfl
  have hInt118 : (12889666357490635291832863255808123071974019996983388373538394793739420401522238438129795894772139261597019352877770576981248735561654396242775805026941840140039 : Int) * 1099511627776 ≤ (3902908212427 : Int) * 3631225042159789026203897586602682906324902141867440212109007127004416408275297990309487600624188413440733956251427539262334229978188913049600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1946759161400714423248080617336578125974673615469141224055903699591196088260070422915241987322751667727001966744734269050403008883545321577573812344943317876736 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogP6) / ((1 : Rat) - (q11EdgeS001G035082F03LogY ^ 2))))) + ((q11EdgeS001G035082F03LogUp - q11EdgeS001G035082F03LogDown) / q11EdgeS001G035082F03LogDown)) + ((q11EdgeS001G035082F03LogK : Rat) * L2.hi))) = N3.frac (3902908212427) 1099511627776 := root129_rup_cert (3902908212427 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G035082F03LogPositive.lo = N3.frac (3902908212425) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G035082F03LogPositive.hi = N3.frac (3902908212427) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3902908212425 : Int) * 1099511627776 = (3902908212425 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogP6) / ((1 : Rat) - (q11EdgeS001G035082F03LogY ^ 2))))) + ((q11EdgeS001G035082F03LogK : Rat) * L2.lo))) = q11EdgeS001G035082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3902908212427 : Int) * 1099511627776 = (3902908212427 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082F03LogY * q11EdgeS001G035082F03LogP6) / ((1 : Rat) - (q11EdgeS001G035082F03LogY ^ 2))))) + ((q11EdgeS001G035082F03LogUp - q11EdgeS001G035082F03LogDown) / q11EdgeS001G035082F03LogDown)) + ((q11EdgeS001G035082F03LogK : Rat) * L2.hi))) = q11EdgeS001G035082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G035082F03LogValue : QI := ⟨((3902908212425 : Rat) / 1099511627776), ((3902908212427 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G035082F03LogValue_exact : logI q11EdgeS001G035082F03LogArgument = q11EdgeS001G035082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G035082F03LogArgument q11EdgeS001G035082F03LogK q11EdgeS001G035082F03LogPositive q11EdgeS001G035082F03LogValue q11EdgeS001G035082F03LogK_exact q11EdgeS001G035082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F03LogArgument = N3.frac (875907540377670012984593796787613293377141241) (25168323431725661139517896296541306025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25168323431725661139517896296541306025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25168323431725661139517896296541306024999999 rfl
  have hInt7 : (0 : Int) * 25168323431725661139517896296541306025000000 < (875907540377670012984593796787613293377141241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 875907540377670012984593796787613293377141240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G035082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082F03LogPositive.lo = N3.frac (3902908212425) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G035082F03LogPositive.hi = N3.frac (3902908212427) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G035082F03LogValue.lo = N3.frac (3902908212425) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G035082F03LogValue.hi = N3.frac (3902908212427) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3902908212425 : Int) * 1099511627776 = (3902908212425 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G035082F03LogPositive.lo = q11EdgeS001G035082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3902908212427 : Int) * 1099511627776 = (3902908212427 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G035082F03LogPositive.hi = q11EdgeS001G035082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G035082F03AtanMagnitude : Rat := ((29588290392191253563829 : Rat) / 663786144050000000000)
def q11EdgeS001G035082F03AtanReduced : Rat := ((663786144050000000000 : Rat) / 29588290392191253563829)
def q11EdgeS001G035082F03AtanRatio : Rat := ((663786144050000000000 : Rat) / 29588290392191253563829)
def q11EdgeS001G035082F03AtanDown : Rat := ((24666534431 : Rat) / 1099511627776)
def q11EdgeS001G035082F03AtanUp : Rat := ((770829201 : Rat) / 34359738368)
def q11EdgeS001G035082F03AtanIndex : Nat := 0
theorem q11EdgeS001G035082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G035082F03AtanArgument = q11EdgeS001G035082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G035082F03AtanArgument = N3.frac (29588290392191253563829) (663786144050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt5 : (0 : Int) * 663786144050000000000 ≤ (29588290392191253563829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29588290392191253563829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G035082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G035082F03AtanMagnitude = N3.frac (29588290392191253563829) (663786144050000000000) := rfl
  have hInt8 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29588290392191253563829 : Int) * 663786144050000000000 = (29588290392191253563829 : Int) * 663786144050000000000 := rfl
  have hBridge11 : q11EdgeS001G035082F03AtanArgument = q11EdgeS001G035082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G035082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G035082F03AtanMagnitude = q11EdgeS001G035082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G035082F03AtanMagnitude = N3.frac (29588290392191253563829) (663786144050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt5 : (1 : Int) * 663786144050000000000 < (29588290392191253563829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28924504248141253563828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G035082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29588290392191253563829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29588290392191253563829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 663786144050000000000 * (29588290392191253563829 : Int) = (663786144050000000000 : Int) * 1 * (29588290392191253563829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G035082F03AtanMagnitude) = N3.frac (663786144050000000000) (29588290392191253563829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G035082F03AtanReduced = N3.frac (663786144050000000000) (29588290392191253563829) := rfl
  have hInt14 : (29588290392191253563829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29588290392191253563829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (663786144050000000000 : Int) * 29588290392191253563829 = (663786144050000000000 : Int) * 29588290392191253563829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G035082F03AtanMagnitude) = q11EdgeS001G035082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G035082F03AtanIndex_exact : atIdx q11EdgeS001G035082F03AtanReduced = q11EdgeS001G035082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G035082F03AtanReduced = N3.frac (663786144050000000000) (29588290392191253563829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29588290392191253563829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29588290392191253563828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (663786144050000000000 : Int) * 8 < (1 : Int) * 29588290392191253563829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24278001239791253563828 rfl
  have hBridge13 : q11EdgeS001G035082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G035082F03AtanIndex]
theorem q11EdgeS001G035082F03AtanRatio_exact : (q11EdgeS001G035082F03AtanReduced - (q11EdgeS001G035082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G035082F03AtanReduced * ((q11EdgeS001G035082F03AtanIndex : Rat) / 4)) = q11EdgeS001G035082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G035082F03AtanReduced = N3.frac (663786144050000000000) (29588290392191253563829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G035082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G035082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G035082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G035082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29588290392191253563829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29588290392191253563829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((663786144050000000000 : Int) * 1 - (0 : Int) * 29588290392191253563829) * (29588290392191253563829 : Int) = (663786144050000000000 : Int) * 29588290392191253563829 * 1 := rfl
  have hBridge16 : (q11EdgeS001G035082F03AtanReduced - ((q11EdgeS001G035082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (663786144050000000000) (29588290392191253563829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29588290392191253563829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (663786144050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29588290392191253563829 * 1 := rfl
  have hBridge22 : (q11EdgeS001G035082F03AtanReduced * ((q11EdgeS001G035082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G035082F03AtanReduced * ((q11EdgeS001G035082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29588290392191253563829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29588290392191253563829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (663786144050000000000 : Int) * 1 * (29588290392191253563829 : Int) = (663786144050000000000 : Int) * 29588290392191253563829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082F03AtanReduced - ((q11EdgeS001G035082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082F03AtanReduced * ((q11EdgeS001G035082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (663786144050000000000) (29588290392191253563829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G035082F03AtanRatio = N3.frac (663786144050000000000) (29588290392191253563829) := rfl
  have hInt35 : (29588290392191253563829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29588290392191253563829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (663786144050000000000 : Int) * 29588290392191253563829 = (663786144050000000000 : Int) * 29588290392191253563829 := rfl
  have hBridge38 : ((q11EdgeS001G035082F03AtanReduced - ((q11EdgeS001G035082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082F03AtanReduced * ((q11EdgeS001G035082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G035082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G035082F03AtanDown_exact : rdn q11EdgeS001G035082F03AtanRatio = q11EdgeS001G035082F03AtanDown := by
  have hBridge1 : q11EdgeS001G035082F03AtanRatio = N3.frac (663786144050000000000) (29588290392191253563829) := rfl
  have hInt2 : 0 < (29588290392191253563829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24666534431 : Int) * 29588290392191253563829 ≤ (663786144050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26157867563560515303701 rfl
  have hInt4 : (663786144050000000000 : Int) * 1099511627776 < ((24666534431 : Int)+1) * 29588290392191253563829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3430422828630738260127 rfl
  have hBridge5 : (rdn q11EdgeS001G035082F03AtanRatio) = N3.frac (24666534431) 1099511627776 := root129_rdn_cert (24666534431 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082F03AtanDown = N3.frac (24666534431) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24666534431 : Int) * 1099511627776 = (24666534431 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G035082F03AtanRatio) = q11EdgeS001G035082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G035082F03AtanUp_exact : rup q11EdgeS001G035082F03AtanRatio = q11EdgeS001G035082F03AtanUp := by
  have hBridge1 : q11EdgeS001G035082F03AtanRatio = N3.frac (663786144050000000000) (29588290392191253563829) := rfl
  have hInt2 : 0 < (29588290392191253563829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24666534432 : Int)-1) * 29588290392191253563829 < (663786144050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26157867563560515303700 rfl
  have hInt4 : (663786144050000000000 : Int) * 1099511627776 ≤ (24666534432 : Int) * 29588290392191253563829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3430422828630738260128 rfl
  have hBridge5 : (rup q11EdgeS001G035082F03AtanRatio) = N3.frac (24666534432) 1099511627776 := root129_rup_cert (24666534432 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082F03AtanUp = N3.frac (770829201) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24666534432 : Int) * 34359738368 = (770829201 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G035082F03AtanRatio) = q11EdgeS001G035082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G035082F03AtanH0 : Rat := ((116181756165858100583827149184525354656384516404017619329758214270106072450458359716286572768918549912348301058774475916569 : Rat) / (45 * 2 ^ 400))
def q11EdgeS001G035082F03AtanH1 : Rat := ((32030133864796092528390760884659949439207193234958938004838309838352839438631903828334012358657191 : Rat) / (45 * 2 ^ 320))
def q11EdgeS001G035082F03AtanH2 : Rat := ((15895909321816038517567063073064792237602710527979877267421660213390131609 : Rat) / (45 * 2 ^ 240))
def q11EdgeS001G035082F03AtanH3 : Rat := ((13148367962010693499696503361358161647359616736925 : Rat) / (63 * 2 ^ 160))
def q11EdgeS001G035082F03AtanH4 : Rat := ((1208428006770309049574917 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G035082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082F03AtanP1 : Rat := ((608437920835708493761 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G035082F03AtanP2 : Rat := ((370196703510879876038960320784279375925121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G035082F03AtanP3 : Rat := ((225241712584392978633367778220845636821854196450519956831670081 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G035082F03AtanP4 : Rat := ((137045599290322300738341868345908662100658385391706355055972159898937265214598864641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G035082F03AtanP5 : Rat := ((83383739491887348150340011119566247854549311169312125343154348512254760454349594733656584316950832004801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G035082F03AtanP6 : Rat := ((50733829087950294317833510860179019219571145695468840023374047964752536808656399481795333971895107018629625288947995630546561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G035082F03AtanH6_exact : hsum (-q11EdgeS001G035082F03AtanDown ^ 2) 6 0 = q11EdgeS001G035082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G035082F03AtanDown = N3.frac (24666534431) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24666534431 : Int) * (24666534431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (608437920835708493761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F03AtanDown ^ 2) = (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) := pow_two q11EdgeS001G035082F03AtanDown
  have hBridge8 : (q11EdgeS001G035082F03AtanDown ^ 2) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F03AtanDown ^ 2)) = N3.frac (-608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G035082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G035082F03AtanH5_exact : hsum (-q11EdgeS001G035082F03AtanDown ^ 2) 5 1 = q11EdgeS001G035082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G035082F03AtanDown = N3.frac (24666534431) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24666534431 : Int) * (24666534431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (608437920835708493761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F03AtanDown ^ 2) = (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) := pow_two q11EdgeS001G035082F03AtanDown
  have hBridge8 : (q11EdgeS001G035082F03AtanDown ^ 2) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F03AtanDown ^ 2)) = N3.frac (-608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-608437920835708493761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F03AtanDown ^ 2)) * q11EdgeS001G035082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082F03AtanDown ^ 2)) * q11EdgeS001G035082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082F03AtanDown ^ 2)) * q11EdgeS001G035082F03AtanH6)) = q11EdgeS001G035082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F03AtanDown ^ 2) 5 0 q11EdgeS001G035082F03AtanH6 q11EdgeS001G035082F03AtanH5 q11EdgeS001G035082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2ddfc49f4e495894 : q11EdgeS001G035082F03AtanH4 = N3.frac (1208428006770309049574917) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G035082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F03AtanH4_exact : hsum (-q11EdgeS001G035082F03AtanDown ^ 2) 4 2 = q11EdgeS001G035082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G035082F03AtanDown = N3.frac (24666534431) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24666534431 : Int) * (24666534431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (608437920835708493761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F03AtanDown ^ 2) = (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) := pow_two q11EdgeS001G035082F03AtanDown
  have hBridge8 : (q11EdgeS001G035082F03AtanDown ^ 2) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F03AtanDown ^ 2)) = N3.frac (-608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F03AtanH4 = N3.frac (1208428006770309049574917) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2ddfc49f4e495894
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-608437920835708493761 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-55312538257791681251 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F03AtanDown ^ 2)) * q11EdgeS001G035082F03AtanH5) = N3.frac (-55312538257791681251) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-55312538257791681251 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208428006770309049574917 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082F03AtanDown ^ 2)) * q11EdgeS001G035082F03AtanH5)) = N3.frac (1208428006770309049574917) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208428006770309049574917 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208428006770309049574917 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082F03AtanDown ^ 2)) * q11EdgeS001G035082F03AtanH5)) = q11EdgeS001G035082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F03AtanDown ^ 2) 4 1 q11EdgeS001G035082F03AtanH5 q11EdgeS001G035082F03AtanH4 q11EdgeS001G035082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b58fa7916d6bfdb5 : q11EdgeS001G035082F03AtanH3 = N3.frac (13148367962010693499696503361358161647359616736925) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G035082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F03AtanH3_exact : hsum (-q11EdgeS001G035082F03AtanDown ^ 2) 3 3 = q11EdgeS001G035082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G035082F03AtanDown = N3.frac (24666534431) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24666534431 : Int) * (24666534431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (608437920835708493761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F03AtanDown ^ 2) = (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) := pow_two q11EdgeS001G035082F03AtanDown
  have hBridge8 : (q11EdgeS001G035082F03AtanDown ^ 2) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F03AtanDown ^ 2)) = N3.frac (-608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F03AtanH3 = N3.frac (13148367962010693499696503361358161647359616736925) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b58fa7916d6bfdb5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F03AtanH4 = N3.frac (1208428006770309049574917) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2ddfc49f4e495894
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-608437920835708493761 : Int) * (1208428006770309049574917 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-735253423918966305237161869769361363396592837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F03AtanDown ^ 2)) * q11EdgeS001G035082F03AtanH4) = N3.frac (-735253423918966305237161869769361363396592837) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-735253423918966305237161869769361363396592837 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13148367962010693499696503361358161647359616736925 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082F03AtanDown ^ 2)) * q11EdgeS001G035082F03AtanH4)) = N3.frac (13148367962010693499696503361358161647359616736925) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13148367962010693499696503361358161647359616736925 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13148367962010693499696503361358161647359616736925 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082F03AtanDown ^ 2)) * q11EdgeS001G035082F03AtanH4)) = q11EdgeS001G035082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F03AtanDown ^ 2) 3 2 q11EdgeS001G035082F03AtanH4 q11EdgeS001G035082F03AtanH3 q11EdgeS001G035082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1f42599489f15e21 : q11EdgeS001G035082F03AtanH2 = N3.frac (15895909321816038517567063073064792237602710527979877267421660213390131609) (((45 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G035082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F03AtanH2_exact : hsum (-q11EdgeS001G035082F03AtanDown ^ 2) 2 4 = q11EdgeS001G035082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G035082F03AtanDown = N3.frac (24666534431) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24666534431 : Int) * (24666534431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (608437920835708493761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F03AtanDown ^ 2) = (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) := pow_two q11EdgeS001G035082F03AtanDown
  have hBridge8 : (q11EdgeS001G035082F03AtanDown ^ 2) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F03AtanDown ^ 2)) = N3.frac (-608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F03AtanH2 = N3.frac (15895909321816038517567063073064792237602710527979877267421660213390131609) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1f42599489f15e21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F03AtanH3 = N3.frac (13148367962010693499696503361358161647359616736925) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b58fa7916d6bfdb5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-608437920835708493761 : Int) * (13148367962010693499696503361358161647359616736925 : Int) * (((9 * 2 ^ 240 : Nat) : Int) : Int) = (-1142852237884089736522886724294880968928908780138671134559119648689275 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F03AtanDown ^ 2)) * q11EdgeS001G035082F03AtanH3) = N3.frac (-1142852237884089736522886724294880968928908780138671134559119648689275) (((9 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 240 : Nat) : Int) + (-1142852237884089736522886724294880968928908780138671134559119648689275 : Int) * 5) * (((45 * 2 ^ 240 : Nat) : Int) : Int) = (15895909321816038517567063073064792237602710527979877267421660213390131609 : Int) * 5 * ((9 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082F03AtanDown ^ 2)) * q11EdgeS001G035082F03AtanH3)) = N3.frac (15895909321816038517567063073064792237602710527979877267421660213390131609) (((45 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (15895909321816038517567063073064792237602710527979877267421660213390131609 : Int) * ((45 * 2 ^ 240 : Nat) : Int) = (15895909321816038517567063073064792237602710527979877267421660213390131609 : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082F03AtanDown ^ 2)) * q11EdgeS001G035082F03AtanH3)) = q11EdgeS001G035082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F03AtanDown ^ 2) 2 3 q11EdgeS001G035082F03AtanH3 q11EdgeS001G035082F03AtanH2 q11EdgeS001G035082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_64dce9a3c83771f0 : q11EdgeS001G035082F03AtanH1 = N3.frac (32030133864796092528390760884659949439207193234958938004838309838352839438631903828334012358657191) (((45 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G035082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F03AtanH1_exact : hsum (-q11EdgeS001G035082F03AtanDown ^ 2) 1 5 = q11EdgeS001G035082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G035082F03AtanDown = N3.frac (24666534431) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24666534431 : Int) * (24666534431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (608437920835708493761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F03AtanDown ^ 2) = (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) := pow_two q11EdgeS001G035082F03AtanDown
  have hBridge8 : (q11EdgeS001G035082F03AtanDown ^ 2) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F03AtanDown ^ 2)) = N3.frac (-608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F03AtanH1 = N3.frac (32030133864796092528390760884659949439207193234958938004838309838352839438631903828334012358657191) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_64dce9a3c83771f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F03AtanH2 = N3.frac (15895909321816038517567063073064792237602710527979877267421660213390131609) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1f42599489f15e21
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-608437920835708493761 : Int) * (15895909321816038517567063073064792237602710527979877267421660213390131609 : Int) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (-9671674017558707534564707883332279833374600390853544367314278980456448077704422010418945391449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F03AtanDown ^ 2)) * q11EdgeS001G035082F03AtanH2) = N3.frac (-9671674017558707534564707883332279833374600390853544367314278980456448077704422010418945391449) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 320 : Nat) : Int) + (-9671674017558707534564707883332279833374600390853544367314278980456448077704422010418945391449 : Int) * 3) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (32030133864796092528390760884659949439207193234958938004838309838352839438631903828334012358657191 : Int) * 3 * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082F03AtanDown ^ 2)) * q11EdgeS001G035082F03AtanH2)) = N3.frac (32030133864796092528390760884659949439207193234958938004838309838352839438631903828334012358657191) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (32030133864796092528390760884659949439207193234958938004838309838352839438631903828334012358657191 : Int) * ((45 * 2 ^ 320 : Nat) : Int) = (32030133864796092528390760884659949439207193234958938004838309838352839438631903828334012358657191 : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082F03AtanDown ^ 2)) * q11EdgeS001G035082F03AtanH2)) = q11EdgeS001G035082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F03AtanDown ^ 2) 1 4 q11EdgeS001G035082F03AtanH2 q11EdgeS001G035082F03AtanH1 q11EdgeS001G035082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_73012146be55b1f6 : q11EdgeS001G035082F03AtanH0 = N3.frac (116181756165858100583827149184525354656384516404017619329758214270106072450458359716286572768918549912348301058774475916569) (((45 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G035082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F03AtanH0_exact : hsum (-q11EdgeS001G035082F03AtanDown ^ 2) 0 6 = q11EdgeS001G035082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G035082F03AtanDown = N3.frac (24666534431) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24666534431 : Int) * (24666534431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (608437920835708493761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F03AtanDown ^ 2) = (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) := pow_two q11EdgeS001G035082F03AtanDown
  have hBridge8 : (q11EdgeS001G035082F03AtanDown ^ 2) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F03AtanDown ^ 2)) = N3.frac (-608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F03AtanH0 = N3.frac (116181756165858100583827149184525354656384516404017619329758214270106072450458359716286572768918549912348301058774475916569) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_73012146be55b1f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F03AtanH1 = N3.frac (32030133864796092528390760884659949439207193234958938004838309838352839438631903828334012358657191) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_64dce9a3c83771f0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-608437920835708493761 : Int) * (32030133864796092528390760884659949439207193234958938004838309838352839438631903828334012358657191 : Int) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (-19488348052785950689213555610179688452244273297438747621456774223070540299494042047468128687652502267341679999161285351 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F03AtanDown ^ 2)) * q11EdgeS001G035082F03AtanH1) = N3.frac (-19488348052785950689213555610179688452244273297438747621456774223070540299494042047468128687652502267341679999161285351) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 400 : Nat) : Int) + (-19488348052785950689213555610179688452244273297438747621456774223070540299494042047468128687652502267341679999161285351 : Int) * 1) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (116181756165858100583827149184525354656384516404017619329758214270106072450458359716286572768918549912348301058774475916569 : Int) * 1 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082F03AtanDown ^ 2)) * q11EdgeS001G035082F03AtanH1)) = N3.frac (116181756165858100583827149184525354656384516404017619329758214270106072450458359716286572768918549912348301058774475916569) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (116181756165858100583827149184525354656384516404017619329758214270106072450458359716286572768918549912348301058774475916569 : Int) * ((45 * 2 ^ 400 : Nat) : Int) = (116181756165858100583827149184525354656384516404017619329758214270106072450458359716286572768918549912348301058774475916569 : Int) * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082F03AtanDown ^ 2)) * q11EdgeS001G035082F03AtanH1)) = q11EdgeS001G035082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F03AtanDown ^ 2) 0 5 q11EdgeS001G035082F03AtanH1 q11EdgeS001G035082F03AtanH0 q11EdgeS001G035082F03AtanH1_exact hBridge33
theorem q11EdgeS001G035082F03AtanP0_exact : (q11EdgeS001G035082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G035082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G035082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_34eeb0edabba7fbc : q11EdgeS001G035082F03AtanP1 = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G035082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F03AtanP1_exact : (q11EdgeS001G035082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G035082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G035082F03AtanP1 = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_34eeb0edabba7fbc
  have hBridge2 : q11EdgeS001G035082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082F03AtanDown = N3.frac (24666534431) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24666534431 : Int) * (24666534431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (608437920835708493761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F03AtanDown ^ 2) = (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) := pow_two q11EdgeS001G035082F03AtanDown
  have hBridge10 : (q11EdgeS001G035082F03AtanDown ^ 2) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (608437920835708493761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (608437920835708493761 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F03AtanP0 * (q11EdgeS001G035082F03AtanDown ^ 2)) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (608437920835708493761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (608437920835708493761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F03AtanP0 * (q11EdgeS001G035082F03AtanDown ^ 2)) = q11EdgeS001G035082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F03AtanDown ^ 2) 0 q11EdgeS001G035082F03AtanP0 q11EdgeS001G035082F03AtanP1 q11EdgeS001G035082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e434ef7567d8991b : q11EdgeS001G035082F03AtanP2 = N3.frac (370196703510879876038960320784279375925121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G035082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F03AtanP2_exact : (q11EdgeS001G035082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G035082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G035082F03AtanP2 = N3.frac (370196703510879876038960320784279375925121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e434ef7567d8991b
  have hBridge2 : q11EdgeS001G035082F03AtanP1 = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_34eeb0edabba7fbc
  have hBridge3 : q11EdgeS001G035082F03AtanDown = N3.frac (24666534431) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24666534431 : Int) * (24666534431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (608437920835708493761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F03AtanDown ^ 2) = (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) := pow_two q11EdgeS001G035082F03AtanDown
  have hBridge10 : (q11EdgeS001G035082F03AtanDown ^ 2) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (608437920835708493761 : Int) * (608437920835708493761 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (370196703510879876038960320784279375925121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F03AtanP1 * (q11EdgeS001G035082F03AtanDown ^ 2)) = N3.frac (370196703510879876038960320784279375925121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (370196703510879876038960320784279375925121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (370196703510879876038960320784279375925121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F03AtanP1 * (q11EdgeS001G035082F03AtanDown ^ 2)) = q11EdgeS001G035082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F03AtanDown ^ 2) 1 q11EdgeS001G035082F03AtanP1 q11EdgeS001G035082F03AtanP2 q11EdgeS001G035082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f93d48e98f04aa64 : q11EdgeS001G035082F03AtanP3 = N3.frac (225241712584392978633367778220845636821854196450519956831670081) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G035082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F03AtanP3_exact : (q11EdgeS001G035082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G035082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G035082F03AtanP3 = N3.frac (225241712584392978633367778220845636821854196450519956831670081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f93d48e98f04aa64
  have hBridge2 : q11EdgeS001G035082F03AtanP2 = N3.frac (370196703510879876038960320784279375925121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e434ef7567d8991b
  have hBridge3 : q11EdgeS001G035082F03AtanDown = N3.frac (24666534431) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24666534431 : Int) * (24666534431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (608437920835708493761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F03AtanDown ^ 2) = (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) := pow_two q11EdgeS001G035082F03AtanDown
  have hBridge10 : (q11EdgeS001G035082F03AtanDown ^ 2) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (370196703510879876038960320784279375925121 : Int) * (608437920835708493761 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (225241712584392978633367778220845636821854196450519956831670081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F03AtanP2 * (q11EdgeS001G035082F03AtanDown ^ 2)) = N3.frac (225241712584392978633367778220845636821854196450519956831670081) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (225241712584392978633367778220845636821854196450519956831670081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (225241712584392978633367778220845636821854196450519956831670081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F03AtanP2 * (q11EdgeS001G035082F03AtanDown ^ 2)) = q11EdgeS001G035082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F03AtanDown ^ 2) 2 q11EdgeS001G035082F03AtanP2 q11EdgeS001G035082F03AtanP3 q11EdgeS001G035082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6a59ad6672152f2f : q11EdgeS001G035082F03AtanP4 = N3.frac (137045599290322300738341868345908662100658385391706355055972159898937265214598864641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G035082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F03AtanP4_exact : (q11EdgeS001G035082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G035082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G035082F03AtanP4 = N3.frac (137045599290322300738341868345908662100658385391706355055972159898937265214598864641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6a59ad6672152f2f
  have hBridge2 : q11EdgeS001G035082F03AtanP3 = N3.frac (225241712584392978633367778220845636821854196450519956831670081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f93d48e98f04aa64
  have hBridge3 : q11EdgeS001G035082F03AtanDown = N3.frac (24666534431) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24666534431 : Int) * (24666534431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (608437920835708493761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F03AtanDown ^ 2) = (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) := pow_two q11EdgeS001G035082F03AtanDown
  have hBridge10 : (q11EdgeS001G035082F03AtanDown ^ 2) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (225241712584392978633367778220845636821854196450519956831670081 : Int) * (608437920835708493761 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (137045599290322300738341868345908662100658385391706355055972159898937265214598864641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F03AtanP3 * (q11EdgeS001G035082F03AtanDown ^ 2)) = N3.frac (137045599290322300738341868345908662100658385391706355055972159898937265214598864641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137045599290322300738341868345908662100658385391706355055972159898937265214598864641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (137045599290322300738341868345908662100658385391706355055972159898937265214598864641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F03AtanP3 * (q11EdgeS001G035082F03AtanDown ^ 2)) = q11EdgeS001G035082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F03AtanDown ^ 2) 3 q11EdgeS001G035082F03AtanP3 q11EdgeS001G035082F03AtanP4 q11EdgeS001G035082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ceda13fb6f785acb : q11EdgeS001G035082F03AtanP5 = N3.frac (83383739491887348150340011119566247854549311169312125343154348512254760454349594733656584316950832004801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G035082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F03AtanP5_exact : (q11EdgeS001G035082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G035082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G035082F03AtanP5 = N3.frac (83383739491887348150340011119566247854549311169312125343154348512254760454349594733656584316950832004801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ceda13fb6f785acb
  have hBridge2 : q11EdgeS001G035082F03AtanP4 = N3.frac (137045599290322300738341868345908662100658385391706355055972159898937265214598864641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6a59ad6672152f2f
  have hBridge3 : q11EdgeS001G035082F03AtanDown = N3.frac (24666534431) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24666534431 : Int) * (24666534431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (608437920835708493761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F03AtanDown ^ 2) = (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) := pow_two q11EdgeS001G035082F03AtanDown
  have hBridge10 : (q11EdgeS001G035082F03AtanDown ^ 2) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137045599290322300738341868345908662100658385391706355055972159898937265214598864641 : Int) * (608437920835708493761 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (83383739491887348150340011119566247854549311169312125343154348512254760454349594733656584316950832004801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F03AtanP4 * (q11EdgeS001G035082F03AtanDown ^ 2)) = N3.frac (83383739491887348150340011119566247854549311169312125343154348512254760454349594733656584316950832004801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83383739491887348150340011119566247854549311169312125343154348512254760454349594733656584316950832004801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (83383739491887348150340011119566247854549311169312125343154348512254760454349594733656584316950832004801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F03AtanP4 * (q11EdgeS001G035082F03AtanDown ^ 2)) = q11EdgeS001G035082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F03AtanDown ^ 2) 4 q11EdgeS001G035082F03AtanP4 q11EdgeS001G035082F03AtanP5 q11EdgeS001G035082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4efcb1e9276e1522 : q11EdgeS001G035082F03AtanP6 = N3.frac (50733829087950294317833510860179019219571145695468840023374047964752536808656399481795333971895107018629625288947995630546561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G035082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F03AtanP6_exact : (q11EdgeS001G035082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G035082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G035082F03AtanP6 = N3.frac (50733829087950294317833510860179019219571145695468840023374047964752536808656399481795333971895107018629625288947995630546561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4efcb1e9276e1522
  have hBridge2 : q11EdgeS001G035082F03AtanP5 = N3.frac (83383739491887348150340011119566247854549311169312125343154348512254760454349594733656584316950832004801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ceda13fb6f785acb
  have hBridge3 : q11EdgeS001G035082F03AtanDown = N3.frac (24666534431) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24666534431 : Int) * (24666534431 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (608437920835708493761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F03AtanDown ^ 2) = (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanDown) := pow_two q11EdgeS001G035082F03AtanDown
  have hBridge10 : (q11EdgeS001G035082F03AtanDown ^ 2) = N3.frac (608437920835708493761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83383739491887348150340011119566247854549311169312125343154348512254760454349594733656584316950832004801 : Int) * (608437920835708493761 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (50733829087950294317833510860179019219571145695468840023374047964752536808656399481795333971895107018629625288947995630546561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F03AtanP5 * (q11EdgeS001G035082F03AtanDown ^ 2)) = N3.frac (50733829087950294317833510860179019219571145695468840023374047964752536808656399481795333971895107018629625288947995630546561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50733829087950294317833510860179019219571145695468840023374047964752536808656399481795333971895107018629625288947995630546561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (50733829087950294317833510860179019219571145695468840023374047964752536808656399481795333971895107018629625288947995630546561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F03AtanP5 * (q11EdgeS001G035082F03AtanDown ^ 2)) = q11EdgeS001G035082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F03AtanDown ^ 2) 5 q11EdgeS001G035082F03AtanP5 q11EdgeS001G035082F03AtanP6 q11EdgeS001G035082F03AtanP5_exact hBridge19
def q11EdgeS001G035082F03AtanSeries : QI := ⟨((45039035233627522531312632234521832842026055390640172619934965438278706317931534918334230513562328907134163979008120441210887479640210860642456716063294164237 : Rat) / (585 * 2 ^ 520)), ((45039035235453745433360116186661362795035725835269342171790276178822939101793554197446090654455386591726264346816779713840501520990429691633878650170436678387 : Rat) / (585 * 2 ^ 520))⟩
def q11EdgeS001G035082F03AtanShifted : QI := ⟨((45039035233627522531312632234521832842026055390640172619934965438278706317931534918334230513562328907134163979008120441210887479640210860642456716063294164237 : Rat) / (585 * 2 ^ 520)), ((45039035235453745433360116186661362795035725835269342171790276178822939101793554197446090654455386591726264346816779713840501520990429691633878650170436678387 : Rat) / (585 * 2 ^ 520))⟩
def q11EdgeS001G035082F03AtanPositive : QI := ⟨((59300358910868261235736159924829893134108362206223499961062726390878577229840581702604880127785547932008523827161505569179903124817384331066622992180999610322776257386281241 : Rat) / (11157989501953125 * 2 ^ 520)), ((59300358910903093673481964721622506099905227676409460866750284753210040413150163880495099187665082265443989522395347208875717446273535522508554007988279733188946940605728487 : Rat) / (11157989501953125 * 2 ^ 520))⟩
def q11EdgeS001G035082F03AtanValue : QI := ⟨((1702446428621 : Rat) / 1099511627776), ((1702446428623 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_19b77cf947ee8e78 : q11EdgeS001G035082F03AtanSeries.lo = N3.frac (45039035233627522531312632234521832842026055390640172619934965438278706317931534918334230513562328907134163979008120441210887479640210860642456716063294164237) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e0abc0425e43974 : q11EdgeS001G035082F03AtanSeries.hi = N3.frac (45039035235453745433360116186661362795035725835269342171790276178822939101793554197446090654455386591726264346816779713840501520990429691633878650170436678387) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F03AtanSeries_exact : atser q11EdgeS001G035082F03AtanRatio = q11EdgeS001G035082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G035082F03AtanRatio q11EdgeS001G035082F03AtanDown q11EdgeS001G035082F03AtanUp q11EdgeS001G035082F03AtanH0 q11EdgeS001G035082F03AtanP6 q11EdgeS001G035082F03AtanSeries
    q11EdgeS001G035082F03AtanDown_exact q11EdgeS001G035082F03AtanUp_exact q11EdgeS001G035082F03AtanH0_exact q11EdgeS001G035082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F03AtanDown = N3.frac (24666534431) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G035082F03AtanUp = N3.frac (770829201) (34359738368) := rfl
  have hBridge6 : q11EdgeS001G035082F03AtanH0 = N3.frac (116181756165858100583827149184525354656384516404017619329758214270106072450458359716286572768918549912348301058774475916569) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_73012146be55b1f6
  have hBridge7 : q11EdgeS001G035082F03AtanP6 = N3.frac (50733829087950294317833510860179019219571145695468840023374047964752536808656399481795333971895107018629625288947995630546561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4efcb1e9276e1522
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (24666534431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24666534431 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G035082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (24666534431 : Int) * (116181756165858100583827149184525354656384516404017619329758214270106072450458359716286572768918549912348301058774475916569 : Int) * (((45 * 2 ^ 440 : Nat) : Int) : Int) = (2865801288719185384711233577112668233024194847854984913928132135198646970121411671673566138667516418047531400130614364860029521887239 : Int) * 1099511627776 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanH0) = N3.frac (2865801288719185384711233577112668233024194847854984913928132135198646970121411671673566138667516418047531400130614364860029521887239) (((45 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24666534431 : Int) * (50733829087950294317833510860179019219571145695468840023374047964752536808656399481795333971895107018629625288947995630546561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1251427742014395262007423952958218204403362414351399583124186798914413923585317936666195163112894643595457410626464057989314302255141791 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanP6) = N3.frac (1251427742014395262007423952958218204403362414351399583124186798914413923585317936666195163112894643595457410626464057989314302255141791) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1251427742014395262007423952958218204403362414351399583124186798914413923585317936666195163112894643595457410626464057989314302255141791 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1251427742014395262007423952958218204403362414351399583124186798914413923585317936666195163112894643595457410626464057989314302255141791 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanP6) / (13 : Rat)) = N3.frac (1251427742014395262007423952958218204403362414351399583124186798914413923585317936666195163112894643595457410626464057989314302255141791) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : ((2865801288719185384711233577112668233024194847854984913928132135198646970121411671673566138667516418047531400130614364860029521887239 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1251427742014395262007423952958218204403362414351399583124186798914413923585317936666195163112894643595457410626464057989314302255141791 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (45039035233627522531312632234521832842026055390640172619934965438278706317931534918334230513562328907134163979008120441210887479640210860642456716063294164237 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanH0) - ((q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanP6) / (13 : Rat))) = N3.frac (45039035233627522531312632234521832842026055390640172619934965438278706317931534918334230513562328907134163979008120441210887479640210860642456716063294164237) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt37 : ((2865801288719185384711233577112668233024194847854984913928132135198646970121411671673566138667516418047531400130614364860029521887239 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1251427742014395262007423952958218204403362414351399583124186798914413923585317936666195163112894643595457410626464057989314302255141791 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (45039035233627522531425260731303128415606723546406412258331268055570332280412711730236527766685007521434121543688280959134478646596592625861495003266256925427 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanH0) + ((q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanP6) / (13 : Rat))) = N3.frac (45039035233627522531425260731303128415606723546406412258331268055570332280412711730236527766685007521434121543688280959134478646596592625861495003266256925427) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((770829201 : Int) * 1099511627776 - (24666534431 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G035082F03AtanUp - q11EdgeS001G035082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt47 : ((45039035233627522531425260731303128415606723546406412258331268055570332280412711730236527766685007521434121543688280959134478646596592625861495003266256925427 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 520 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (45039035235453745433360116186661362795035725835269342171790276178822939101793554197446090654455386591726264346816779713840501520990429691633878650170436678387 : Int) * ((585 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanH0) + ((q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G035082F03AtanUp - q11EdgeS001G035082F03AtanDown)) = N3.frac (45039035235453745433360116186661362795035725835269342171790276178822939101793554197446090654455386591726264346816779713840501520990429691633878650170436678387) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G035082F03AtanSeries.lo = N3.frac (45039035233627522531312632234521832842026055390640172619934965438278706317931534918334230513562328907134163979008120441210887479640210860642456716063294164237) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19b77cf947ee8e78
  have hBridge52 : q11EdgeS001G035082F03AtanSeries.hi = N3.frac (45039035235453745433360116186661362795035725835269342171790276178822939101793554197446090654455386591726264346816779713840501520990429691633878650170436678387) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e0abc0425e43974
  have hInt53 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt54 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (45039035233627522531312632234521832842026055390640172619934965438278706317931534918334230513562328907134163979008120441210887479640210860642456716063294164237 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (45039035233627522531312632234521832842026055390640172619934965438278706317931534918334230513562328907134163979008120441210887479640210860642456716063294164237 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanH0) - ((q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanP6) / (13 : Rat))) = q11EdgeS001G035082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt58 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (45039035235453745433360116186661362795035725835269342171790276178822939101793554197446090654455386591726264346816779713840501520990429691633878650170436678387 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (45039035235453745433360116186661362795035725835269342171790276178822939101793554197446090654455386591726264346816779713840501520990429691633878650170436678387 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanH0) + ((q11EdgeS001G035082F03AtanDown * q11EdgeS001G035082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G035082F03AtanUp - q11EdgeS001G035082F03AtanDown)) = q11EdgeS001G035082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8a8c7c88bc2cb745 : q11EdgeS001G035082F03AtanShifted.lo = N3.frac (45039035233627522531312632234521832842026055390640172619934965438278706317931534918334230513562328907134163979008120441210887479640210860642456716063294164237) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a16b97a7cec525cd : q11EdgeS001G035082F03AtanShifted.hi = N3.frac (45039035235453745433360116186661362795035725835269342171790276178822939101793554197446090654455386591726264346816779713840501520990429691633878650170436678387) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F03AtanShifted_exact : atanS q11EdgeS001G035082F03AtanReduced = q11EdgeS001G035082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G035082F03AtanReduced q11EdgeS001G035082F03AtanRatio q11EdgeS001G035082F03AtanIndex q11EdgeS001G035082F03AtanSeries q11EdgeS001G035082F03AtanShifted
    q11EdgeS001G035082F03AtanIndex_exact q11EdgeS001G035082F03AtanRatio_exact q11EdgeS001G035082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F03AtanSeries.lo = N3.frac (45039035233627522531312632234521832842026055390640172619934965438278706317931534918334230513562328907134163979008120441210887479640210860642456716063294164237) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19b77cf947ee8e78
  have hBridge5 : q11EdgeS001G035082F03AtanSeries.hi = N3.frac (45039035235453745433360116186661362795035725835269342171790276178822939101793554197446090654455386591726264346816779713840501520990429691633878650170436678387) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e0abc0425e43974
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt8 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt9 : ((0 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (45039035233627522531312632234521832842026055390640172619934965438278706317931534918334230513562328907134163979008120441210887479640210860642456716063294164237 : Int) * 1) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (45039035233627522531312632234521832842026055390640172619934965438278706317931534918334230513562328907134163979008120441210887479640210860642456716063294164237 : Int) * 1 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G035082F03AtanSeries.lo) = N3.frac (45039035233627522531312632234521832842026055390640172619934965438278706317931534918334230513562328907134163979008120441210887479640210860642456716063294164237) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt13 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt14 : ((0 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (45039035235453745433360116186661362795035725835269342171790276178822939101793554197446090654455386591726264346816779713840501520990429691633878650170436678387 : Int) * 1) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (45039035235453745433360116186661362795035725835269342171790276178822939101793554197446090654455386591726264346816779713840501520990429691633878650170436678387 : Int) * 1 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G035082F03AtanSeries.hi) = N3.frac (45039035235453745433360116186661362795035725835269342171790276178822939101793554197446090654455386591726264346816779713840501520990429691633878650170436678387) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G035082F03AtanShifted.lo = N3.frac (45039035233627522531312632234521832842026055390640172619934965438278706317931534918334230513562328907134163979008120441210887479640210860642456716063294164237) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a8c7c88bc2cb745
  have hBridge17 : q11EdgeS001G035082F03AtanShifted.hi = N3.frac (45039035235453745433360116186661362795035725835269342171790276178822939101793554197446090654455386591726264346816779713840501520990429691633878650170436678387) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a16b97a7cec525cd
  have hInt18 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt19 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt20 : (45039035233627522531312632234521832842026055390640172619934965438278706317931534918334230513562328907134163979008120441210887479640210860642456716063294164237 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (45039035233627522531312632234521832842026055390640172619934965438278706317931534918334230513562328907134163979008120441210887479640210860642456716063294164237 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G035082F03AtanSeries.lo) = q11EdgeS001G035082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt23 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt24 : (45039035235453745433360116186661362795035725835269342171790276178822939101793554197446090654455386591726264346816779713840501520990429691633878650170436678387 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (45039035235453745433360116186661362795035725835269342171790276178822939101793554197446090654455386591726264346816779713840501520990429691633878650170436678387 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G035082F03AtanSeries.hi) = q11EdgeS001G035082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G035082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c43e68cb13f4b5e5 : q11EdgeS001G035082F03AtanPositive.lo = N3.frac (59300358910868261235736159924829893134108362206223499961062726390878577229840581702604880127785547932008523827161505569179903124817384331066622992180999610322776257386281241) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_90bbb89e460c58f7 : q11EdgeS001G035082F03AtanPositive.hi = N3.frac (59300358910903093673481964721622506099905227676409460866750284753210040413150163880495099187665082265443989522395347208875717446273535522508554007988279733188946940605728487) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F03AtanPositive_exact : atanP q11EdgeS001G035082F03AtanMagnitude = q11EdgeS001G035082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G035082F03AtanMagnitude q11EdgeS001G035082F03AtanReduced q11EdgeS001G035082F03AtanShifted q11EdgeS001G035082F03AtanPositive
    q11EdgeS001G035082F03AtanReduced_exact q11EdgeS001G035082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F03AtanMagnitude = N3.frac (29588290392191253563829) (663786144050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt7 : (1 : Int) * 663786144050000000000 < (29588290392191253563829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28924504248141253563828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G035082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G035082F03AtanShifted.lo = N3.frac (45039035233627522531312632234521832842026055390640172619934965438278706317931534918334230513562328907134163979008120441210887479640210860642456716063294164237) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a8c7c88bc2cb745
  have hBridge24 : q11EdgeS001G035082F03AtanShifted.hi = N3.frac (45039035235453745433360116186661362795035725835269342171790276178822939101793554197446090654455386591726264346816779713840501520990429691633878650170436678387) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a16b97a7cec525cd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt33 : ((157079632679489661923 : Int) * ((585 * 2 ^ 520 : Nat) : Int) - (45039035235453745433360116186661362795035725835269342171790276178822939101793554197446090654455386591726264346816779713840501520990429691633878650170436678387 : Int) * 100000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (59300358910868261235736159924829893134108362206223499961062726390878577229840581702604880127785547932008523827161505569179903124817384331066622992180999610322776257386281241 : Int) * 100000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082F03AtanShifted.hi) = N3.frac (59300358910868261235736159924829893134108362206223499961062726390878577229840581702604880127785547932008523827161505569179903124817384331066622992180999610322776257386281241) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt42 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt43 : ((314159265358979323847 : Int) * ((585 * 2 ^ 520 : Nat) : Int) - (45039035233627522531312632234521832842026055390640172619934965438278706317931534918334230513562328907134163979008120441210887479640210860642456716063294164237 : Int) * 200000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (59300358910903093673481964721622506099905227676409460866750284753210040413150163880495099187665082265443989522395347208875717446273535522508554007988279733188946940605728487 : Int) * 200000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082F03AtanShifted.lo) = N3.frac (59300358910903093673481964721622506099905227676409460866750284753210040413150163880495099187665082265443989522395347208875717446273535522508554007988279733188946940605728487) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G035082F03AtanPositive.lo = N3.frac (59300358910868261235736159924829893134108362206223499961062726390878577229840581702604880127785547932008523827161505569179903124817384331066622992180999610322776257386281241) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c43e68cb13f4b5e5
  have hBridge46 : q11EdgeS001G035082F03AtanPositive.hi = N3.frac (59300358910903093673481964721622506099905227676409460866750284753210040413150163880495099187665082265443989522395347208875717446273535522508554007988279733188946940605728487) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90bbb89e460c58f7
  have hInt47 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt48 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt49 : (59300358910868261235736159924829893134108362206223499961062726390878577229840581702604880127785547932008523827161505569179903124817384331066622992180999610322776257386281241 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (59300358910868261235736159924829893134108362206223499961062726390878577229840581702604880127785547932008523827161505569179903124817384331066622992180999610322776257386281241 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082F03AtanShifted.hi) = q11EdgeS001G035082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt52 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt53 : (59300358910903093673481964721622506099905227676409460866750284753210040413150163880495099187665082265443989522395347208875717446273535522508554007988279733188946940605728487 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (59300358910903093673481964721622506099905227676409460866750284753210040413150163880495099187665082265443989522395347208875717446273535522508554007988279733188946940605728487 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082F03AtanShifted.lo) = q11EdgeS001G035082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G035082F03AtanValue_exact : atanI q11EdgeS001G035082F03AtanArgument = q11EdgeS001G035082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G035082F03AtanArgument q11EdgeS001G035082F03AtanMagnitude q11EdgeS001G035082F03AtanPositive q11EdgeS001G035082F03AtanValue
    q11EdgeS001G035082F03AtanMagnitude_exact q11EdgeS001G035082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F03AtanArgument = N3.frac (29588290392191253563829) (663786144050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt7 : (0 : Int) * 663786144050000000000 ≤ (29588290392191253563829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29588290392191253563829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G035082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082F03AtanPositive.lo = N3.frac (59300358910868261235736159924829893134108362206223499961062726390878577229840581702604880127785547932008523827161505569179903124817384331066622992180999610322776257386281241) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c43e68cb13f4b5e5
  have hBridge10 : q11EdgeS001G035082F03AtanPositive.hi = N3.frac (59300358910903093673481964721622506099905227676409460866750284753210040413150163880495099187665082265443989522395347208875717446273535522508554007988279733188946940605728487) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90bbb89e460c58f7
  have hInt11 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt12 : (1702446428621 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) ≤ (59300358910868261235736159924829893134108362206223499961062726390878577229840581702604880127785547932008523827161505569179903124817384331066622992180999610322776257386281241 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26351006461285662326916650014833194222404861084559214934263130672023514253265805265717975879471770317002299982972654477005523346342598059787842256230612326235230503243350016 rfl
  have hInt13 : (59300358910868261235736159924829893134108362206223499961062726390878577229840581702604880127785547932008523827161505569179903124817384331066622992180999610322776257386281241 : Int) * 1099511627776 < ((1702446428621 : Int)+1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11947663651099197552237669438049715858529850854144643102691378334701251164668887026416284200741308321663074221319798353802318555244261038936101516565086873764769496756649983 rfl
  have hBridge14 : (rdn q11EdgeS001G035082F03AtanPositive.lo) = N3.frac (1702446428621) 1099511627776 := root129_rdn_cert (1702446428621 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt16 : ((1702446428623 : Int)-1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) < (59300358910903093673481964721622506099905227676409460866750284753210040413150163880495099187665082265443989522395347208875717446273535522508554007988279733188946940605728487 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26351006674196818684357116477624850224123621981081868335376508805832124185845068930950925223766720493505672002433903724303400555035110732027653087227519636699720171663654911 rfl
  have hInt17 : (59300358910903093673481964721622506099905227676409460866750284753210040413150163880495099187665082265443989522395347208875717446273535522508554007988279733188946940605728487 : Int) * 1099511627776 ≤ (1702446428623 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11947663438188041194797202975258059856811089957621989701578000200892641232089623361183334856446358145159702201858549106504441346551748366696290685568179563300279828336345088 rfl
  have hBridge18 : (rup q11EdgeS001G035082F03AtanPositive.hi) = N3.frac (1702446428623) 1099511627776 := root129_rup_cert (1702446428623 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G035082F03AtanValue.lo = N3.frac (1702446428621) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G035082F03AtanValue.hi = N3.frac (1702446428623) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1702446428621 : Int) * 1099511627776 = (1702446428621 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G035082F03AtanPositive.lo) = q11EdgeS001G035082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1702446428623 : Int) * 1099511627776 = (1702446428623 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G035082F03AtanPositive.hi) = q11EdgeS001G035082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G035082F03 : EV := ⟨⟨((5249872477879 : Rat) / 1099511627776), ((2624936238943 : Rat) / 549755813888)⟩, ⟨((3902908212425 : Rat) / 2199023255552), ((3902908212427 : Rat) / 2199023255552)⟩, ⟨((1702446428621 : Rat) / 1099511627776), ((1702446428623 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G035082F03AtU_exact : edge q11EdgeS001G035082F03U q11EdgeS001G035082Y = q11EdgeS001G035082F03 := by
  refine q11Edge082_exact q11EdgeS001G035082F03U q11EdgeS001G035082Y q11EdgeS001G035082F03LogArgument q11EdgeS001G035082F03AtanArgument q11EdgeS001G035082F03LogValue q11EdgeS001G035082F03AtanValue q11EdgeS001G035082F03
    q11EdgeS001G035082F03LogArgument_exact q11EdgeS001G035082F03AtanArgument_exact q11EdgeS001G035082F03LogValue_exact q11EdgeS001G035082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F03U = N3.frac (29588290392191253563829) (5016804105376814605000) := rfl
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
  have hInt18 : (0 : Int) * 5016804105376814605000 ≤ (29588290392191253563829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29588290392191253563829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G035082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003360821075362921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003360821075362920 rfl
  have hInt22 : (0 : Int) * 1003360821075362921 ≤ (132757228810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132757228810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G035082F03LogValue.lo = N3.frac (3902908212425) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G035082F03LogValue.hi = N3.frac (3902908212427) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3902908212425 : Int) * (2199023255552 : Int) = (3902908212425 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F03LogValue.lo) = N3.frac (3902908212425) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3902908212427 : Int) * (2199023255552 : Int) = (3902908212427 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F03LogValue.hi) = N3.frac (3902908212427) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G035082F03AtanValue.lo = N3.frac (1702446428621) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G035082F03AtanValue.hi = N3.frac (1702446428623) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3902908212425 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1703884956873 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F03LogValue.lo) - (1 : Rat)) = N3.frac (1703884956873) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29588290392191253563829 : Int) * (1703884956873 : Int) * (11032068896272361720386640936960000 : Int) = (50415042898844594334572583217746717 : Int) * 5016804105376814605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F03LogValue.lo) - (1 : Rat))) = N3.frac (50415042898844594334572583217746717) (11032068896272361720386640936960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (132757228810000000 : Int) * (1702446428621 : Int) * (8618803825212782594052063232 : Int) = (1765719297353167420086015625 : Int) * 1003360821075362921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G035082Y * q11EdgeS001G035082F03AtanValue.lo) = N3.frac (1765719297353167420086015625) (8618803825212782594052063232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50415042898844594334572583217746717 : Int) * 8618803825212782594052063232 + (1765719297353167420086015625 : Int) * 11032068896272361720386640936960000) * (11032068896272361720386640936960000 : Int) = (52675163599456648632282683217746717 : Int) * 11032068896272361720386640936960000 * 8618803825212782594052063232 := rfl
  have hBridge57 : ((q11EdgeS001G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F03AtanValue.lo)) = N3.frac (52675163599456648632282683217746717) (11032068896272361720386640936960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3902908212427 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1703884956875 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F03LogValue.hi) - (1 : Rat)) = N3.frac (1703884956875) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17651310234035778752618625499136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29588290392191253563829 : Int) * (1703884956875 : Int) * (17651310234035778752618625499136 : Int) = (80664068638246033464571145159799 : Int) * 5016804105376814605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F03LogValue.hi) - (1 : Rat))) = N3.frac (80664068638246033464571145159799) (17651310234035778752618625499136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (132757228810000000 : Int) * (1702446428623 : Int) * (8618803825212782594052063232 : Int) = (1765719297355241751786171875 : Int) * 1003360821075362921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G035082Y * q11EdgeS001G035082F03AtanValue.hi) = N3.frac (1765719297355241751786171875) (8618803825212782594052063232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17651310234035778752618625499136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17651310234035778752618625499136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((80664068638246033464571145159799 : Int) * 8618803825212782594052063232 + (1765719297355241751786171875 : Int) * 17651310234035778752618625499136) * (17651310234035778752618625499136 : Int) = (84280261759229568572229225159799 : Int) * 17651310234035778752618625499136 * 8618803825212782594052063232 := rfl
  have hBridge77 : ((q11EdgeS001G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F03AtanValue.hi)) = N3.frac (84280261759229568572229225159799) (17651310234035778752618625499136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11032068896272361720386640936960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5249872477879 : Int) * 11032068896272361720386640936960000 ≤ (52675163599456648632282683217746717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 454755357215081673996826042171392 rfl
  have hInt80 : (52675163599456648632282683217746717 : Int) * 1099511627776 < ((5249872477879 : Int)+1) * 11032068896272361720386640936960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10577313539057280046389814894788607 rfl
  have hBridge81 : (rdn ((q11EdgeS001G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F03AtanValue.lo))) = N3.frac (5249872477879) 1099511627776 := root129_rdn_cert (5249872477879 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17651310234035778752618625499136 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5249872477886 : Int)-1) * 17651310234035778752618625499136 < (84280261759229568572229225159799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3595268766389702897854960369663 rfl
  have hInt84 : (84280261759229568572229225159799 : Int) * 1099511627776 ≤ (5249872477886 : Int) * 17651310234035778752618625499136 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14056041467646075854763665129472 rfl
  have hBridge85 : (rup ((q11EdgeS001G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F03AtanValue.hi))) = N3.frac (5249872477886) 1099511627776 := root129_rup_cert (5249872477886 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G035082F03.g.lo = N3.frac (5249872477879) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5249872477879 : Int) * 1099511627776 = (5249872477879 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F03AtanValue.lo))) = q11EdgeS001G035082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G035082F03.g.hi = N3.frac (2624936238943) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5249872477886 : Int) * 549755813888 = (2624936238943 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F03AtanValue.hi))) = q11EdgeS001G035082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G035082F03.l.lo = N3.frac (3902908212425) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3902908212425 : Int) * 2199023255552 = (3902908212425 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F03LogValue.lo) = q11EdgeS001G035082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G035082F03.l.hi = N3.frac (3902908212427) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3902908212427 : Int) * 2199023255552 = (3902908212427 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F03LogValue.hi) = q11EdgeS001G035082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G035082F03.a.lo = N3.frac (1702446428621) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1702446428621 : Int) * 1099511627776 = (1702446428621 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G035082F03AtanValue.lo = q11EdgeS001G035082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G035082F03.a.hi = N3.frac (1702446428623) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1702446428623 : Int) * 1099511627776 = (1702446428623 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G035082F03AtanValue.hi = q11EdgeS001G035082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G035082F03_exact : edge (q11EdgeS001G035082X + frequencyEdge 3) q11EdgeS001G035082Y = q11EdgeS001G035082F03 := by
  rw [q11EdgeS001G035082F03U_exact]
  exact q11EdgeS001G035082F03AtU_exact

end Li2Lean.P0.Q11Data
end
