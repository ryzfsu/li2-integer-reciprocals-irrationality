/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G015.Coordinates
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
def q11EdgeS001G015082P00U : Rat := ((10778369739728720254191 : Rat) / 5009071115120639045000)
def q11EdgeS001G015082P00LogArgument : Rat := ((116411103420320476872890857861166195653064481 : Rat) / 25090793436335922336315924129178512025000000)
def q11EdgeS001G015082P00AtanArgument : Rat := ((1197596637747635583799 : Rat) / 54188647850000000000)
theorem q11EdgeS001G015082P00U_exact : q11EdgeS001G015082X - pinnedEdge 0 = q11EdgeS001G015082P00U := by
  have hBridge1 : q11EdgeS001G015082X = N3.frac (12030637518508880015441) (5009071115120639045000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030637518508880015441 : Int) * 32 - (8 : Int) * 5009071115120639045000) * (5009071115120639045000 : Int) = (10778369739728720254191 : Int) * 5009071115120639045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G015082X - pinnedEdge 0) = N3.frac (10778369739728720254191) (5009071115120639045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G015082P00U = N3.frac (10778369739728720254191) (5009071115120639045000) := rfl
  have hInt9 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10778369739728720254191 : Int) * 5009071115120639045000 = (10778369739728720254191 : Int) * 5009071115120639045000 := rfl
  have hBridge12 : (q11EdgeS001G015082X - pinnedEdge 0) = q11EdgeS001G015082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G015082P00LogArgument_exact : q11EdgeS001G015082P00U ^ 2 + q11EdgeS001G015082Y ^ 2 = q11EdgeS001G015082P00LogArgument := by
  have hBridge1 : q11EdgeS001G015082P00U = N3.frac (10778369739728720254191) (5009071115120639045000) := rfl
  have hInt2 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10778369739728720254191 : Int) * (10778369739728720254191 : Int) * (25090793436335922336315924129178512025000000 : Int) = (116173254246299760793468357861166195653064481 : Int) * 5009071115120639045000 * 5009071115120639045000 := rfl
  have hBridge6 : (q11EdgeS001G015082P00U * q11EdgeS001G015082P00U) = N3.frac (116173254246299760793468357861166195653064481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P00U ^ 2) = (q11EdgeS001G015082P00U * q11EdgeS001G015082P00U) := pow_two q11EdgeS001G015082P00U
  have hBridge8 : (q11EdgeS001G015082P00U ^ 2) = N3.frac (116173254246299760793468357861166195653064481) (25090793436335922336315924129178512025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt10 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003631737453436893452636965167140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97539566130000000 : Int) * (97539566130000000 : Int) * (1003631737453436893452636965167140481 : Int) = (9513966960828643176900000000000000 : Int) * 1001814223024127809 * 1001814223024127809 := rfl
  have hBridge14 : (q11EdgeS001G015082Y * q11EdgeS001G015082Y) = N3.frac (9513966960828643176900000000000000) (1003631737453436893452636965167140481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G015082Y ^ 2) = (q11EdgeS001G015082Y * q11EdgeS001G015082Y) := pow_two q11EdgeS001G015082Y
  have hBridge16 : (q11EdgeS001G015082Y ^ 2) = N3.frac (9513966960828643176900000000000000) (1003631737453436893452636965167140481) := hBridge15.trans hBridge14
  have hInt17 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003631737453436893452636965167140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((116173254246299760793468357861166195653064481 : Int) * 1003631737453436893452636965167140481 + (9513966960828643176900000000000000 : Int) * 25090793436335922336315924129178512025000000) * (25090793436335922336315924129178512025000000 : Int) = (116411103420320476872890857861166195653064481 : Int) * 25090793436335922336315924129178512025000000 * 1003631737453436893452636965167140481 := rfl
  have hBridge21 : ((q11EdgeS001G015082P00U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = N3.frac (116411103420320476872890857861166195653064481) (25090793436335922336315924129178512025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G015082P00LogArgument = N3.frac (116411103420320476872890857861166195653064481) (25090793436335922336315924129178512025000000) := rfl
  have hInt23 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116411103420320476872890857861166195653064481 : Int) * 25090793436335922336315924129178512025000000 = (116411103420320476872890857861166195653064481 : Int) * 25090793436335922336315924129178512025000000 := rfl
  have hBridge26 : ((q11EdgeS001G015082P00U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = q11EdgeS001G015082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G015082P00AtanArgument_exact : q11EdgeS001G015082P00U / q11EdgeS001G015082Y = q11EdgeS001G015082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G015082P00U = N3.frac (10778369739728720254191) (5009071115120639045000) := rfl
  have hBridge2 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54188647850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (97539566130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10778369739728720254191 : Int) * 1001814223024127809 * (54188647850000000000 : Int) = (1197596637747635583799 : Int) * 5009071115120639045000 * (97539566130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G015082P00U / q11EdgeS001G015082Y) = N3.frac (1197596637747635583799) (54188647850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G015082P00AtanArgument = N3.frac (1197596637747635583799) (54188647850000000000) := rfl
  have hInt10 : (54188647850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (54188647850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1197596637747635583799 : Int) * 54188647850000000000 = (1197596637747635583799 : Int) * 54188647850000000000 := rfl
  have hBridge13 : (q11EdgeS001G015082P00U / q11EdgeS001G015082Y) = q11EdgeS001G015082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G015082P00LogK : Int := 2
def q11EdgeS001G015082P00LogDown : Rat := ((318830495879 : Rat) / 274877906944)
def q11EdgeS001G015082P00LogUp : Rat := ((1275321983517 : Rat) / 1099511627776)
def q11EdgeS001G015082P00LogY : Rat := ((43952588935 : Rat) / 593708402823)
theorem q11EdgeS001G015082P00LogK_exact : logRed q11EdgeS001G015082P00LogArgument = q11EdgeS001G015082P00LogK := by
  have hBridge1 : q11EdgeS001G015082P00LogArgument = N3.frac (116411103420320476872890857861166195653064481) (25090793436335922336315924129178512025000000) := rfl
  have hInt2 : (25090793436335922336315924129178512025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3631218147264603192890839244990038069426079 : Int) * 116411103420320476872890857861166195653064481 + (16847379193309972090835581965745772250189970 : Int) * 25090793436335922336315924129178512025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G015082P00LogArgument.num = (116411103420320476872890857861166195653064481 : Int) ∧ q11EdgeS001G015082P00LogArgument.den = (25090793436335922336315924129178512025000000 : Nat) := N3.canonical hInt2 (-3631218147264603192890839244990038069426079) (16847379193309972090835581965745772250189970) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116411103420320476872890857861166195653064481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116411103420320476872890857861166195653064481 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116411103420320476872890857861166195653064481 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25090793436335922336315924129178512025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25090793436335922336315924129178512025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25090793436335922336315924129178512025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100363173745343689345263696516714048100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116411103420320476872890857861166195653064481 : Int) * 1 * (100363173745343689345263696516714048100000000 : Int) = (116411103420320476872890857861166195653064481 : Int) * 25090793436335922336315924129178512025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G015082P00LogArgument / pow2z (2 : Int)) = N3.frac (116411103420320476872890857861166195653064481) (100363173745343689345263696516714048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100363173745343689345263696516714048100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100363173745343689345263696516714048099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116411103420320476872890857861166195653064481 : Int) * 3 ≤ (4 : Int) * 100363173745343689345263696516714048100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52219384720413326762382212483357605440806557 rfl
  have hBridge42 : (q11EdgeS001G015082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100363173745343689345263696516714048100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100363173745343689345263696516714048099999999 rfl
  have hInt45 : (2 : Int) * 100363173745343689345263696516714048100000000 ≤ (116411103420320476872890857861166195653064481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148506962770274051928145180550070490759193443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G015082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G015082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G015082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116411103420320476872890857861166195653064481 : Int) - (Nat.log2 25090793436335922336315924129178512025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G015082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G015082P00LogDown_exact : rdn (q11EdgeS001G015082P00LogArgument / pow2z q11EdgeS001G015082P00LogK) = q11EdgeS001G015082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G015082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G015082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P00LogArgument = N3.frac (116411103420320476872890857861166195653064481) (25090793436335922336315924129178512025000000) := rfl
  have hInt10 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100363173745343689345263696516714048100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116411103420320476872890857861166195653064481 : Int) * 1 * (100363173745343689345263696516714048100000000 : Int) = (116411103420320476872890857861166195653064481 : Int) * 25090793436335922336315924129178512025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P00LogArgument / pow2z q11EdgeS001G015082P00LogK) = N3.frac (116411103420320476872890857861166195653064481) (100363173745343689345263696516714048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100363173745343689345263696516714048100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1275321983516 : Int) * 100363173745343689345263696516714048100000000 ≤ (116411103420320476872890857861166195653064481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4200077161776571957869730692391747398624256 rfl
  have hInt18 : (116411103420320476872890857861166195653064481 : Int) * 1099511627776 < ((1275321983516 : Int)+1) * 100363173745343689345263696516714048100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96163096583567117387393965824322300701375743 rfl
  have hBridge19 : (rdn (q11EdgeS001G015082P00LogArgument / pow2z q11EdgeS001G015082P00LogK)) = N3.frac (1275321983516) 1099511627776 := root129_rdn_cert (1275321983516 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082P00LogDown = N3.frac (318830495879) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275321983516 : Int) * 274877906944 = (318830495879 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G015082P00LogArgument / pow2z q11EdgeS001G015082P00LogK)) = q11EdgeS001G015082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082P00LogUp_exact : rup (q11EdgeS001G015082P00LogArgument / pow2z q11EdgeS001G015082P00LogK) = q11EdgeS001G015082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G015082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G015082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P00LogArgument = N3.frac (116411103420320476872890857861166195653064481) (25090793436335922336315924129178512025000000) := rfl
  have hInt10 : (25090793436335922336315924129178512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100363173745343689345263696516714048100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116411103420320476872890857861166195653064481 : Int) * 1 * (100363173745343689345263696516714048100000000 : Int) = (116411103420320476872890857861166195653064481 : Int) * 25090793436335922336315924129178512025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P00LogArgument / pow2z q11EdgeS001G015082P00LogK) = N3.frac (116411103420320476872890857861166195653064481) (100363173745343689345263696516714048100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100363173745343689345263696516714048100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1275321983517 : Int)-1) * 100363173745343689345263696516714048100000000 < (116411103420320476872890857861166195653064481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4200077161776571957869730692391747398624255 rfl
  have hInt18 : (116411103420320476872890857861166195653064481 : Int) * 1099511627776 ≤ (1275321983517 : Int) * 100363173745343689345263696516714048100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96163096583567117387393965824322300701375744 rfl
  have hBridge19 : (rup (q11EdgeS001G015082P00LogArgument / pow2z q11EdgeS001G015082P00LogK)) = N3.frac (1275321983517) 1099511627776 := root129_rup_cert (1275321983517 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082P00LogUp = N3.frac (1275321983517) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275321983517 : Int) * 1099511627776 = (1275321983517 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G015082P00LogArgument / pow2z q11EdgeS001G015082P00LogK)) = q11EdgeS001G015082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082P00LogY_exact : logCoordinate q11EdgeS001G015082P00LogDown = q11EdgeS001G015082P00LogY := by
  have hBridge1 : q11EdgeS001G015082P00LogDown = N3.frac (318830495879) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((318830495879 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (43952588935 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G015082P00LogDown - (1 : Rat)) = N3.frac (43952588935) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((318830495879 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (593708402823 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G015082P00LogDown + (1 : Rat)) = N3.frac (593708402823) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43952588935 : Int) * 274877906944 * (593708402823 : Int) = (43952588935 : Int) * 274877906944 * (593708402823 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G015082P00LogDown - (1 : Rat)) / (q11EdgeS001G015082P00LogDown + (1 : Rat))) = N3.frac (43952588935) (593708402823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G015082P00LogDown = ((q11EdgeS001G015082P00LogDown - (1 : Rat)) / (q11EdgeS001G015082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G015082P00LogDown = N3.frac (43952588935) (593708402823) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G015082P00LogY = N3.frac (43952588935) (593708402823) := rfl
  have hInt23 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43952588935 : Int) * 593708402823 = (43952588935 : Int) * 593708402823 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G015082P00LogDown = q11EdgeS001G015082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G015082P00LogH0 : Rat := ((15547271956186614850789984191678469526860356119887175817471963676419443083619618888199787474889876052777991645664650324 : Rat) / 15518827898866624345580856099203594167531630394466298524880595568787463418205552887591660023932755374210124922031676999)
def q11EdgeS001G015082P00LogH1 : Rat := ((14723891972435892217699071663576636605496944556288221839021322598697240212158458322954131488157 : Rat) / 44026334176812125249758029945272328000891805661631673747640219206192187707806379393889334378231)
def q11EdgeS001G015082P00LogH2 : Rat := ((125392102239361790996926389993273880377460935451867204701227506539263264 : Rat) / 624505314988993214579905639225166959221724329589629462992068274879568195)
def q11EdgeS001G015082P00LogH3 : Rat := ((50836690881798984947356270799976779857032129013 : Rat) / 354339643071996863707328128523658915946346114391)
def q11EdgeS001G015082P00LogH4 : Rat := ((48083614988590317752724 : Rat) / 430820704823223775340291)
def q11EdgeS001G015082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082P00LogP1 : Rat := ((1931830074089084434225 : Rat) / 352489667582637634369329)
def q11EdgeS001G015082P00LogP2 : Rat := ((3731967435155037454330195801721188351350625 : Rat) / 124248965752518380780491681430373905591575910241)
def q11EdgeS001G015082P00LogP3 : Rat := ((7209526926753606414378384662851222389487418239170980942725140625 : Rat) / 43796476635591731931577798075531189348017030906285702599443749147398289)
def q11EdgeS001G015082P00LogP4 : Rat := ((13927580937057668686555217550639571302433454520963765054829790745575082532261687890625 : Rat) / 15437805490570485477187880630160426701611412374857859625795921020353104780659379787467688678081)
def q11EdgeS001G015082P00LogP5 : Rat := ((26905719713517836108916126477077412196228813323682895458902774125064164873099901054755210431629861806640625 : Rat) / 5441666925576608536762118372448013539264337930527143638594494550094305354435713350194478190210186949398355492140977649)
def q11EdgeS001G015082P00LogP6 : Rat := ((51977278507585300948702478186214885111958194661050672400489842632094166253763092983542659827387436541704896568815766426025390625 : Rat) / 1918131365691932470656411050878348190891635715001774340491091737908563335972668197991241136213863246323813900179668031816722930417177600127521)
theorem q11EdgeS001G015082P00LogH6_exact : hsum (q11EdgeS001G015082P00LogY ^ 2) 6 0 = q11EdgeS001G015082P00LogH6 := by
  have hBridge1 : q11EdgeS001G015082P00LogY = N3.frac (43952588935) (593708402823) := rfl
  have hInt2 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43952588935 : Int) * (43952588935 : Int) * (352489667582637634369329 : Int) = (1931830074089084434225 : Int) * 593708402823 * 593708402823 := rfl
  have hBridge6 : (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) = N3.frac (1931830074089084434225) (352489667582637634369329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P00LogY ^ 2) = (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) := pow_two q11EdgeS001G015082P00LogY
  have hBridge8 : (q11EdgeS001G015082P00LogY ^ 2) = N3.frac (1931830074089084434225) (352489667582637634369329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G015082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G015082P00LogH5_exact : hsum (q11EdgeS001G015082P00LogY ^ 2) 5 1 = q11EdgeS001G015082P00LogH5 := by
  have hBridge1 : q11EdgeS001G015082P00LogY = N3.frac (43952588935) (593708402823) := rfl
  have hInt2 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43952588935 : Int) * (43952588935 : Int) * (352489667582637634369329 : Int) = (1931830074089084434225 : Int) * 593708402823 * 593708402823 := rfl
  have hBridge6 : (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) = N3.frac (1931830074089084434225) (352489667582637634369329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P00LogY ^ 2) = (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) := pow_two q11EdgeS001G015082P00LogY
  have hBridge8 : (q11EdgeS001G015082P00LogY ^ 2) = N3.frac (1931830074089084434225) (352489667582637634369329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1931830074089084434225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 352489667582637634369329 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G015082P00LogY ^ 2) * q11EdgeS001G015082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082P00LogY ^ 2) * q11EdgeS001G015082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082P00LogY ^ 2) * q11EdgeS001G015082P00LogH6)) = q11EdgeS001G015082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P00LogY ^ 2) 5 0 q11EdgeS001G015082P00LogH6 q11EdgeS001G015082P00LogH5 q11EdgeS001G015082P00LogH6_exact hBridge32
theorem q11EdgeS001G015082P00LogH4_exact : hsum (q11EdgeS001G015082P00LogY ^ 2) 4 2 = q11EdgeS001G015082P00LogH4 := by
  have hBridge1 : q11EdgeS001G015082P00LogY = N3.frac (43952588935) (593708402823) := rfl
  have hInt2 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43952588935 : Int) * (43952588935 : Int) * (352489667582637634369329 : Int) = (1931830074089084434225 : Int) * 593708402823 * 593708402823 := rfl
  have hBridge6 : (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) = N3.frac (1931830074089084434225) (352489667582637634369329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P00LogY ^ 2) = (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) := pow_two q11EdgeS001G015082P00LogY
  have hBridge8 : (q11EdgeS001G015082P00LogY ^ 2) = N3.frac (1931830074089084434225) (352489667582637634369329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P00LogH4 = N3.frac (48083614988590317752724) (430820704823223775340291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3877386343409013978062619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1931830074089084434225 : Int) * (1 : Int) * (3877386343409013978062619 : Int) = (1931830074089084434225 : Int) * 352489667582637634369329 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G015082P00LogY ^ 2) * q11EdgeS001G015082P00LogH5) = N3.frac (1931830074089084434225) (3877386343409013978062619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3877386343409013978062619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (430820704823223775340291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3877386343409013978062619 + (1931830074089084434225 : Int) * 9) * (430820704823223775340291 : Int) = (48083614988590317752724 : Int) * 9 * 3877386343409013978062619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082P00LogY ^ 2) * q11EdgeS001G015082P00LogH5)) = N3.frac (48083614988590317752724) (430820704823223775340291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (430820704823223775340291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (430820704823223775340291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48083614988590317752724 : Int) * 430820704823223775340291 = (48083614988590317752724 : Int) * 430820704823223775340291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082P00LogY ^ 2) * q11EdgeS001G015082P00LogH5)) = q11EdgeS001G015082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P00LogY ^ 2) 4 1 q11EdgeS001G015082P00LogH5 q11EdgeS001G015082P00LogH4 q11EdgeS001G015082P00LogH5_exact hBridge32
theorem q11EdgeS001G015082P00LogH3_exact : hsum (q11EdgeS001G015082P00LogY ^ 2) 3 3 = q11EdgeS001G015082P00LogH3 := by
  have hBridge1 : q11EdgeS001G015082P00LogY = N3.frac (43952588935) (593708402823) := rfl
  have hInt2 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43952588935 : Int) * (43952588935 : Int) * (352489667582637634369329 : Int) = (1931830074089084434225 : Int) * 593708402823 * 593708402823 := rfl
  have hBridge6 : (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) = N3.frac (1931830074089084434225) (352489667582637634369329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P00LogY ^ 2) = (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) := pow_two q11EdgeS001G015082P00LogY
  have hBridge8 : (q11EdgeS001G015082P00LogY ^ 2) = N3.frac (1931830074089084434225) (352489667582637634369329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P00LogH3 = N3.frac (50836690881798984947356270799976779857032129013) (354339643071996863707328128523658915946346114391) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P00LogH4 = N3.frac (48083614988590317752724) (430820704823223775340291) := rfl
  have hInt19 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (430820704823223775340291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50619949010285266243904018360522702278049444913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1931830074089084434225 : Int) * (48083614988590317752724 : Int) * (50619949010285266243904018360522702278049444913 : Int) = (30963124501959814778893205636296796997526300 : Int) * 352489667582637634369329 * 430820704823223775340291 := rfl
  have hBridge23 : ((q11EdgeS001G015082P00LogY ^ 2) * q11EdgeS001G015082P00LogH4) = N3.frac (30963124501959814778893205636296796997526300) (50619949010285266243904018360522702278049444913) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50619949010285266243904018360522702278049444913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (354339643071996863707328128523658915946346114391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50619949010285266243904018360522702278049444913 + (30963124501959814778893205636296796997526300 : Int) * 7) * (354339643071996863707328128523658915946346114391 : Int) = (50836690881798984947356270799976779857032129013 : Int) * 7 * 50619949010285266243904018360522702278049444913 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082P00LogY ^ 2) * q11EdgeS001G015082P00LogH4)) = N3.frac (50836690881798984947356270799976779857032129013) (354339643071996863707328128523658915946346114391) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (354339643071996863707328128523658915946346114391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354339643071996863707328128523658915946346114391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50836690881798984947356270799976779857032129013 : Int) * 354339643071996863707328128523658915946346114391 = (50836690881798984947356270799976779857032129013 : Int) * 354339643071996863707328128523658915946346114391 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082P00LogY ^ 2) * q11EdgeS001G015082P00LogH4)) = q11EdgeS001G015082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P00LogY ^ 2) 3 2 q11EdgeS001G015082P00LogH4 q11EdgeS001G015082P00LogH3 q11EdgeS001G015082P00LogH4_exact hBridge32
theorem q11EdgeS001G015082P00LogH2_exact : hsum (q11EdgeS001G015082P00LogY ^ 2) 2 4 = q11EdgeS001G015082P00LogH2 := by
  have hBridge1 : q11EdgeS001G015082P00LogY = N3.frac (43952588935) (593708402823) := rfl
  have hInt2 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43952588935 : Int) * (43952588935 : Int) * (352489667582637634369329 : Int) = (1931830074089084434225 : Int) * 593708402823 * 593708402823 := rfl
  have hBridge6 : (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) = N3.frac (1931830074089084434225) (352489667582637634369329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P00LogY ^ 2) = (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) := pow_two q11EdgeS001G015082P00LogY
  have hBridge8 : (q11EdgeS001G015082P00LogY ^ 2) = N3.frac (1931830074089084434225) (352489667582637634369329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P00LogH2 = N3.frac (125392102239361790996926389993273880377460935451867204701227506539263264) (624505314988993214579905639225166959221724329589629462992068274879568195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P00LogH3 = N3.frac (50836690881798984947356270799976779857032129013) (354339643071996863707328128523658915946346114391) := rfl
  have hInt19 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (354339643071996863707328128523658915946346114391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124901062997798642915981127845033391844344865917925892598413654975913639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1931830074089084434225 : Int) * (50836690881798984947356270799976779857032129013 : Int) * (124901062997798642915981127845033391844344865917925892598413654975913639 : Int) = (98207848312629616189052429648097706623213906788262420562770312669925 : Int) * 352489667582637634369329 * 354339643071996863707328128523658915946346114391 := rfl
  have hBridge23 : ((q11EdgeS001G015082P00LogY ^ 2) * q11EdgeS001G015082P00LogH3) = N3.frac (98207848312629616189052429648097706623213906788262420562770312669925) (124901062997798642915981127845033391844344865917925892598413654975913639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124901062997798642915981127845033391844344865917925892598413654975913639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (624505314988993214579905639225166959221724329589629462992068274879568195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124901062997798642915981127845033391844344865917925892598413654975913639 + (98207848312629616189052429648097706623213906788262420562770312669925 : Int) * 5) * (624505314988993214579905639225166959221724329589629462992068274879568195 : Int) = (125392102239361790996926389993273880377460935451867204701227506539263264 : Int) * 5 * 124901062997798642915981127845033391844344865917925892598413654975913639 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082P00LogY ^ 2) * q11EdgeS001G015082P00LogH3)) = N3.frac (125392102239361790996926389993273880377460935451867204701227506539263264) (624505314988993214579905639225166959221724329589629462992068274879568195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (624505314988993214579905639225166959221724329589629462992068274879568195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (624505314988993214579905639225166959221724329589629462992068274879568195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (125392102239361790996926389993273880377460935451867204701227506539263264 : Int) * 624505314988993214579905639225166959221724329589629462992068274879568195 = (125392102239361790996926389993273880377460935451867204701227506539263264 : Int) * 624505314988993214579905639225166959221724329589629462992068274879568195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082P00LogY ^ 2) * q11EdgeS001G015082P00LogH3)) = q11EdgeS001G015082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P00LogY ^ 2) 2 3 q11EdgeS001G015082P00LogH3 q11EdgeS001G015082P00LogH2 q11EdgeS001G015082P00LogH3_exact hBridge32
theorem q11EdgeS001G015082P00LogH1_exact : hsum (q11EdgeS001G015082P00LogY ^ 2) 1 5 = q11EdgeS001G015082P00LogH1 := by
  have hBridge1 : q11EdgeS001G015082P00LogY = N3.frac (43952588935) (593708402823) := rfl
  have hInt2 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43952588935 : Int) * (43952588935 : Int) * (352489667582637634369329 : Int) = (1931830074089084434225 : Int) * 593708402823 * 593708402823 := rfl
  have hBridge6 : (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) = N3.frac (1931830074089084434225) (352489667582637634369329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P00LogY ^ 2) = (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) := pow_two q11EdgeS001G015082P00LogY
  have hBridge8 : (q11EdgeS001G015082P00LogY ^ 2) = N3.frac (1931830074089084434225) (352489667582637634369329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P00LogH1 = N3.frac (14723891972435892217699071663576636605496944556288221839021322598697240212158458322954131488157) (44026334176812125249758029945272328000891805661631673747640219206192187707806379393889334378231) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P00LogH2 = N3.frac (125392102239361790996926389993273880377460935451867204701227506539263264) (624505314988993214579905639225166959221724329589629462992068274879568195) := rfl
  have hInt19 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (624505314988993214579905639225166959221724329589629462992068274879568195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44026334176812125249758029945272328000891805661631673747640219206192187707806379393889334378231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1931830074089084434225 : Int) * (125392102239361790996926389993273880377460935451867204701227506539263264 : Int) * (44026334176812125249758029945272328000891805661631673747640219206192187707806379393889334378231 : Int) = (48447246831850467779728348485860605199676002410997256474582863299844309556331858324353362080 : Int) * 352489667582637634369329 * 624505314988993214579905639225166959221724329589629462992068274879568195 := rfl
  have hBridge23 : ((q11EdgeS001G015082P00LogY ^ 2) * q11EdgeS001G015082P00LogH2) = N3.frac (48447246831850467779728348485860605199676002410997256474582863299844309556331858324353362080) (44026334176812125249758029945272328000891805661631673747640219206192187707806379393889334378231) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44026334176812125249758029945272328000891805661631673747640219206192187707806379393889334378231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44026334176812125249758029945272328000891805661631673747640219206192187707806379393889334378231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44026334176812125249758029945272328000891805661631673747640219206192187707806379393889334378231 + (48447246831850467779728348485860605199676002410997256474582863299844309556331858324353362080 : Int) * 3) * (44026334176812125249758029945272328000891805661631673747640219206192187707806379393889334378231 : Int) = (14723891972435892217699071663576636605496944556288221839021322598697240212158458322954131488157 : Int) * 3 * 44026334176812125249758029945272328000891805661631673747640219206192187707806379393889334378231 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082P00LogY ^ 2) * q11EdgeS001G015082P00LogH2)) = N3.frac (14723891972435892217699071663576636605496944556288221839021322598697240212158458322954131488157) (44026334176812125249758029945272328000891805661631673747640219206192187707806379393889334378231) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44026334176812125249758029945272328000891805661631673747640219206192187707806379393889334378231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44026334176812125249758029945272328000891805661631673747640219206192187707806379393889334378231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14723891972435892217699071663576636605496944556288221839021322598697240212158458322954131488157 : Int) * 44026334176812125249758029945272328000891805661631673747640219206192187707806379393889334378231 = (14723891972435892217699071663576636605496944556288221839021322598697240212158458322954131488157 : Int) * 44026334176812125249758029945272328000891805661631673747640219206192187707806379393889334378231 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082P00LogY ^ 2) * q11EdgeS001G015082P00LogH2)) = q11EdgeS001G015082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P00LogY ^ 2) 1 4 q11EdgeS001G015082P00LogH2 q11EdgeS001G015082P00LogH1 q11EdgeS001G015082P00LogH2_exact hBridge32
theorem q11EdgeS001G015082P00LogH0_exact : hsum (q11EdgeS001G015082P00LogY ^ 2) 0 6 = q11EdgeS001G015082P00LogH0 := by
  have hBridge1 : q11EdgeS001G015082P00LogY = N3.frac (43952588935) (593708402823) := rfl
  have hInt2 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43952588935 : Int) * (43952588935 : Int) * (352489667582637634369329 : Int) = (1931830074089084434225 : Int) * 593708402823 * 593708402823 := rfl
  have hBridge6 : (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) = N3.frac (1931830074089084434225) (352489667582637634369329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P00LogY ^ 2) = (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) := pow_two q11EdgeS001G015082P00LogY
  have hBridge8 : (q11EdgeS001G015082P00LogY ^ 2) = N3.frac (1931830074089084434225) (352489667582637634369329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P00LogH0 = N3.frac (15547271956186614850789984191678469526860356119887175817471963676419443083619618888199787474889876052777991645664650324) (15518827898866624345580856099203594167531630394466298524880595568787463418205552887591660023932755374210124922031676999) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P00LogH1 = N3.frac (14723891972435892217699071663576636605496944556288221839021322598697240212158458322954131488157) (44026334176812125249758029945272328000891805661631673747640219206192187707806379393889334378231) := rfl
  have hInt19 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44026334176812125249758029945272328000891805661631673747640219206192187707806379393889334378231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15518827898866624345580856099203594167531630394466298524880595568787463418205552887591660023932755374210124922031676999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1931830074089084434225 : Int) * (14723891972435892217699071663576636605496944556288221839021322598697240212158458322954131488157 : Int) * (15518827898866624345580856099203594167531630394466298524880595568787463418205552887591660023932755374210124922031676999 : Int) = (28444057319990505209128092474875359328725725420877292591368107631979665414066000608127450957120678567866723632973325 : Int) * 352489667582637634369329 * 44026334176812125249758029945272328000891805661631673747640219206192187707806379393889334378231 := rfl
  have hBridge23 : ((q11EdgeS001G015082P00LogY ^ 2) * q11EdgeS001G015082P00LogH1) = N3.frac (28444057319990505209128092474875359328725725420877292591368107631979665414066000608127450957120678567866723632973325) (15518827898866624345580856099203594167531630394466298524880595568787463418205552887591660023932755374210124922031676999) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15518827898866624345580856099203594167531630394466298524880595568787463418205552887591660023932755374210124922031676999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15518827898866624345580856099203594167531630394466298524880595568787463418205552887591660023932755374210124922031676999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15518827898866624345580856099203594167531630394466298524880595568787463418205552887591660023932755374210124922031676999 + (28444057319990505209128092474875359328725725420877292591368107631979665414066000608127450957120678567866723632973325 : Int) * 1) * (15518827898866624345580856099203594167531630394466298524880595568787463418205552887591660023932755374210124922031676999 : Int) = (15547271956186614850789984191678469526860356119887175817471963676419443083619618888199787474889876052777991645664650324 : Int) * 1 * 15518827898866624345580856099203594167531630394466298524880595568787463418205552887591660023932755374210124922031676999 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082P00LogY ^ 2) * q11EdgeS001G015082P00LogH1)) = N3.frac (15547271956186614850789984191678469526860356119887175817471963676419443083619618888199787474889876052777991645664650324) (15518827898866624345580856099203594167531630394466298524880595568787463418205552887591660023932755374210124922031676999) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15518827898866624345580856099203594167531630394466298524880595568787463418205552887591660023932755374210124922031676999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15518827898866624345580856099203594167531630394466298524880595568787463418205552887591660023932755374210124922031676999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15547271956186614850789984191678469526860356119887175817471963676419443083619618888199787474889876052777991645664650324 : Int) * 15518827898866624345580856099203594167531630394466298524880595568787463418205552887591660023932755374210124922031676999 = (15547271956186614850789984191678469526860356119887175817471963676419443083619618888199787474889876052777991645664650324 : Int) * 15518827898866624345580856099203594167531630394466298524880595568787463418205552887591660023932755374210124922031676999 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082P00LogY ^ 2) * q11EdgeS001G015082P00LogH1)) = q11EdgeS001G015082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P00LogY ^ 2) 0 5 q11EdgeS001G015082P00LogH1 q11EdgeS001G015082P00LogH0 q11EdgeS001G015082P00LogH1_exact hBridge32
theorem q11EdgeS001G015082P00LogP0_exact : (q11EdgeS001G015082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G015082P00LogP0 := by
  have hBridge1 : q11EdgeS001G015082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G015082P00LogP1_exact : (q11EdgeS001G015082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G015082P00LogP1 := by
  have hBridge1 : q11EdgeS001G015082P00LogP1 = N3.frac (1931830074089084434225) (352489667582637634369329) := rfl
  have hBridge2 : q11EdgeS001G015082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082P00LogY = N3.frac (43952588935) (593708402823) := rfl
  have hInt4 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43952588935 : Int) * (43952588935 : Int) * (352489667582637634369329 : Int) = (1931830074089084434225 : Int) * 593708402823 * 593708402823 := rfl
  have hBridge8 : (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) = N3.frac (1931830074089084434225) (352489667582637634369329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P00LogY ^ 2) = (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) := pow_two q11EdgeS001G015082P00LogY
  have hBridge10 : (q11EdgeS001G015082P00LogY ^ 2) = N3.frac (1931830074089084434225) (352489667582637634369329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1931830074089084434225 : Int) * (352489667582637634369329 : Int) = (1931830074089084434225 : Int) * 1 * 352489667582637634369329 := rfl
  have hBridge15 : (q11EdgeS001G015082P00LogP0 * (q11EdgeS001G015082P00LogY ^ 2)) = N3.frac (1931830074089084434225) (352489667582637634369329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1931830074089084434225 : Int) * 352489667582637634369329 = (1931830074089084434225 : Int) * 352489667582637634369329 := rfl
  have hBridge19 : (q11EdgeS001G015082P00LogP0 * (q11EdgeS001G015082P00LogY ^ 2)) = q11EdgeS001G015082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P00LogY ^ 2) 0 q11EdgeS001G015082P00LogP0 q11EdgeS001G015082P00LogP1 q11EdgeS001G015082P00LogP0_exact hBridge19
theorem q11EdgeS001G015082P00LogP2_exact : (q11EdgeS001G015082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G015082P00LogP2 := by
  have hBridge1 : q11EdgeS001G015082P00LogP2 = N3.frac (3731967435155037454330195801721188351350625) (124248965752518380780491681430373905591575910241) := rfl
  have hBridge2 : q11EdgeS001G015082P00LogP1 = N3.frac (1931830074089084434225) (352489667582637634369329) := rfl
  have hBridge3 : q11EdgeS001G015082P00LogY = N3.frac (43952588935) (593708402823) := rfl
  have hInt4 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43952588935 : Int) * (43952588935 : Int) * (352489667582637634369329 : Int) = (1931830074089084434225 : Int) * 593708402823 * 593708402823 := rfl
  have hBridge8 : (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) = N3.frac (1931830074089084434225) (352489667582637634369329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P00LogY ^ 2) = (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) := pow_two q11EdgeS001G015082P00LogY
  have hBridge10 : (q11EdgeS001G015082P00LogY ^ 2) = N3.frac (1931830074089084434225) (352489667582637634369329) := hBridge9.trans hBridge8
  have hInt11 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124248965752518380780491681430373905591575910241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1931830074089084434225 : Int) * (1931830074089084434225 : Int) * (124248965752518380780491681430373905591575910241 : Int) = (3731967435155037454330195801721188351350625 : Int) * 352489667582637634369329 * 352489667582637634369329 := rfl
  have hBridge15 : (q11EdgeS001G015082P00LogP1 * (q11EdgeS001G015082P00LogY ^ 2)) = N3.frac (3731967435155037454330195801721188351350625) (124248965752518380780491681430373905591575910241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124248965752518380780491681430373905591575910241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124248965752518380780491681430373905591575910241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3731967435155037454330195801721188351350625 : Int) * 124248965752518380780491681430373905591575910241 = (3731967435155037454330195801721188351350625 : Int) * 124248965752518380780491681430373905591575910241 := rfl
  have hBridge19 : (q11EdgeS001G015082P00LogP1 * (q11EdgeS001G015082P00LogY ^ 2)) = q11EdgeS001G015082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P00LogY ^ 2) 1 q11EdgeS001G015082P00LogP1 q11EdgeS001G015082P00LogP2 q11EdgeS001G015082P00LogP1_exact hBridge19
theorem q11EdgeS001G015082P00LogP3_exact : (q11EdgeS001G015082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G015082P00LogP3 := by
  have hBridge1 : q11EdgeS001G015082P00LogP3 = N3.frac (7209526926753606414378384662851222389487418239170980942725140625) (43796476635591731931577798075531189348017030906285702599443749147398289) := rfl
  have hBridge2 : q11EdgeS001G015082P00LogP2 = N3.frac (3731967435155037454330195801721188351350625) (124248965752518380780491681430373905591575910241) := rfl
  have hBridge3 : q11EdgeS001G015082P00LogY = N3.frac (43952588935) (593708402823) := rfl
  have hInt4 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43952588935 : Int) * (43952588935 : Int) * (352489667582637634369329 : Int) = (1931830074089084434225 : Int) * 593708402823 * 593708402823 := rfl
  have hBridge8 : (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) = N3.frac (1931830074089084434225) (352489667582637634369329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P00LogY ^ 2) = (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) := pow_two q11EdgeS001G015082P00LogY
  have hBridge10 : (q11EdgeS001G015082P00LogY ^ 2) = N3.frac (1931830074089084434225) (352489667582637634369329) := hBridge9.trans hBridge8
  have hInt11 : (124248965752518380780491681430373905591575910241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43796476635591731931577798075531189348017030906285702599443749147398289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3731967435155037454330195801721188351350625 : Int) * (1931830074089084434225 : Int) * (43796476635591731931577798075531189348017030906285702599443749147398289 : Int) = (7209526926753606414378384662851222389487418239170980942725140625 : Int) * 124248965752518380780491681430373905591575910241 * 352489667582637634369329 := rfl
  have hBridge15 : (q11EdgeS001G015082P00LogP2 * (q11EdgeS001G015082P00LogY ^ 2)) = N3.frac (7209526926753606414378384662851222389487418239170980942725140625) (43796476635591731931577798075531189348017030906285702599443749147398289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43796476635591731931577798075531189348017030906285702599443749147398289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43796476635591731931577798075531189348017030906285702599443749147398289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7209526926753606414378384662851222389487418239170980942725140625 : Int) * 43796476635591731931577798075531189348017030906285702599443749147398289 = (7209526926753606414378384662851222389487418239170980942725140625 : Int) * 43796476635591731931577798075531189348017030906285702599443749147398289 := rfl
  have hBridge19 : (q11EdgeS001G015082P00LogP2 * (q11EdgeS001G015082P00LogY ^ 2)) = q11EdgeS001G015082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P00LogY ^ 2) 2 q11EdgeS001G015082P00LogP2 q11EdgeS001G015082P00LogP3 q11EdgeS001G015082P00LogP2_exact hBridge19
theorem q11EdgeS001G015082P00LogP4_exact : (q11EdgeS001G015082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G015082P00LogP4 := by
  have hBridge1 : q11EdgeS001G015082P00LogP4 = N3.frac (13927580937057668686555217550639571302433454520963765054829790745575082532261687890625) (15437805490570485477187880630160426701611412374857859625795921020353104780659379787467688678081) := rfl
  have hBridge2 : q11EdgeS001G015082P00LogP3 = N3.frac (7209526926753606414378384662851222389487418239170980942725140625) (43796476635591731931577798075531189348017030906285702599443749147398289) := rfl
  have hBridge3 : q11EdgeS001G015082P00LogY = N3.frac (43952588935) (593708402823) := rfl
  have hInt4 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43952588935 : Int) * (43952588935 : Int) * (352489667582637634369329 : Int) = (1931830074089084434225 : Int) * 593708402823 * 593708402823 := rfl
  have hBridge8 : (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) = N3.frac (1931830074089084434225) (352489667582637634369329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P00LogY ^ 2) = (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) := pow_two q11EdgeS001G015082P00LogY
  have hBridge10 : (q11EdgeS001G015082P00LogY ^ 2) = N3.frac (1931830074089084434225) (352489667582637634369329) := hBridge9.trans hBridge8
  have hInt11 : (43796476635591731931577798075531189348017030906285702599443749147398289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15437805490570485477187880630160426701611412374857859625795921020353104780659379787467688678081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7209526926753606414378384662851222389487418239170980942725140625 : Int) * (1931830074089084434225 : Int) * (15437805490570485477187880630160426701611412374857859625795921020353104780659379787467688678081 : Int) = (13927580937057668686555217550639571302433454520963765054829790745575082532261687890625 : Int) * 43796476635591731931577798075531189348017030906285702599443749147398289 * 352489667582637634369329 := rfl
  have hBridge15 : (q11EdgeS001G015082P00LogP3 * (q11EdgeS001G015082P00LogY ^ 2)) = N3.frac (13927580937057668686555217550639571302433454520963765054829790745575082532261687890625) (15437805490570485477187880630160426701611412374857859625795921020353104780659379787467688678081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15437805490570485477187880630160426701611412374857859625795921020353104780659379787467688678081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15437805490570485477187880630160426701611412374857859625795921020353104780659379787467688678081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13927580937057668686555217550639571302433454520963765054829790745575082532261687890625 : Int) * 15437805490570485477187880630160426701611412374857859625795921020353104780659379787467688678081 = (13927580937057668686555217550639571302433454520963765054829790745575082532261687890625 : Int) * 15437805490570485477187880630160426701611412374857859625795921020353104780659379787467688678081 := rfl
  have hBridge19 : (q11EdgeS001G015082P00LogP3 * (q11EdgeS001G015082P00LogY ^ 2)) = q11EdgeS001G015082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P00LogY ^ 2) 3 q11EdgeS001G015082P00LogP3 q11EdgeS001G015082P00LogP4 q11EdgeS001G015082P00LogP3_exact hBridge19
theorem q11EdgeS001G015082P00LogP5_exact : (q11EdgeS001G015082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G015082P00LogP5 := by
  have hBridge1 : q11EdgeS001G015082P00LogP5 = N3.frac (26905719713517836108916126477077412196228813323682895458902774125064164873099901054755210431629861806640625) (5441666925576608536762118372448013539264337930527143638594494550094305354435713350194478190210186949398355492140977649) := rfl
  have hBridge2 : q11EdgeS001G015082P00LogP4 = N3.frac (13927580937057668686555217550639571302433454520963765054829790745575082532261687890625) (15437805490570485477187880630160426701611412374857859625795921020353104780659379787467688678081) := rfl
  have hBridge3 : q11EdgeS001G015082P00LogY = N3.frac (43952588935) (593708402823) := rfl
  have hInt4 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43952588935 : Int) * (43952588935 : Int) * (352489667582637634369329 : Int) = (1931830074089084434225 : Int) * 593708402823 * 593708402823 := rfl
  have hBridge8 : (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) = N3.frac (1931830074089084434225) (352489667582637634369329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P00LogY ^ 2) = (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) := pow_two q11EdgeS001G015082P00LogY
  have hBridge10 : (q11EdgeS001G015082P00LogY ^ 2) = N3.frac (1931830074089084434225) (352489667582637634369329) := hBridge9.trans hBridge8
  have hInt11 : (15437805490570485477187880630160426701611412374857859625795921020353104780659379787467688678081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5441666925576608536762118372448013539264337930527143638594494550094305354435713350194478190210186949398355492140977649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13927580937057668686555217550639571302433454520963765054829790745575082532261687890625 : Int) * (1931830074089084434225 : Int) * (5441666925576608536762118372448013539264337930527143638594494550094305354435713350194478190210186949398355492140977649 : Int) = (26905719713517836108916126477077412196228813323682895458902774125064164873099901054755210431629861806640625 : Int) * 15437805490570485477187880630160426701611412374857859625795921020353104780659379787467688678081 * 352489667582637634369329 := rfl
  have hBridge15 : (q11EdgeS001G015082P00LogP4 * (q11EdgeS001G015082P00LogY ^ 2)) = N3.frac (26905719713517836108916126477077412196228813323682895458902774125064164873099901054755210431629861806640625) (5441666925576608536762118372448013539264337930527143638594494550094305354435713350194478190210186949398355492140977649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5441666925576608536762118372448013539264337930527143638594494550094305354435713350194478190210186949398355492140977649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5441666925576608536762118372448013539264337930527143638594494550094305354435713350194478190210186949398355492140977649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26905719713517836108916126477077412196228813323682895458902774125064164873099901054755210431629861806640625 : Int) * 5441666925576608536762118372448013539264337930527143638594494550094305354435713350194478190210186949398355492140977649 = (26905719713517836108916126477077412196228813323682895458902774125064164873099901054755210431629861806640625 : Int) * 5441666925576608536762118372448013539264337930527143638594494550094305354435713350194478190210186949398355492140977649 := rfl
  have hBridge19 : (q11EdgeS001G015082P00LogP4 * (q11EdgeS001G015082P00LogY ^ 2)) = q11EdgeS001G015082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P00LogY ^ 2) 4 q11EdgeS001G015082P00LogP4 q11EdgeS001G015082P00LogP5 q11EdgeS001G015082P00LogP4_exact hBridge19
theorem q11EdgeS001G015082P00LogP6_exact : (q11EdgeS001G015082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G015082P00LogP6 := by
  have hBridge1 : q11EdgeS001G015082P00LogP6 = N3.frac (51977278507585300948702478186214885111958194661050672400489842632094166253763092983542659827387436541704896568815766426025390625) (1918131365691932470656411050878348190891635715001774340491091737908563335972668197991241136213863246323813900179668031816722930417177600127521) := rfl
  have hBridge2 : q11EdgeS001G015082P00LogP5 = N3.frac (26905719713517836108916126477077412196228813323682895458902774125064164873099901054755210431629861806640625) (5441666925576608536762118372448013539264337930527143638594494550094305354435713350194478190210186949398355492140977649) := rfl
  have hBridge3 : q11EdgeS001G015082P00LogY = N3.frac (43952588935) (593708402823) := rfl
  have hInt4 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43952588935 : Int) * (43952588935 : Int) * (352489667582637634369329 : Int) = (1931830074089084434225 : Int) * 593708402823 * 593708402823 := rfl
  have hBridge8 : (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) = N3.frac (1931830074089084434225) (352489667582637634369329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P00LogY ^ 2) = (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) := pow_two q11EdgeS001G015082P00LogY
  have hBridge10 : (q11EdgeS001G015082P00LogY ^ 2) = N3.frac (1931830074089084434225) (352489667582637634369329) := hBridge9.trans hBridge8
  have hInt11 : (5441666925576608536762118372448013539264337930527143638594494550094305354435713350194478190210186949398355492140977649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1918131365691932470656411050878348190891635715001774340491091737908563335972668197991241136213863246323813900179668031816722930417177600127521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26905719713517836108916126477077412196228813323682895458902774125064164873099901054755210431629861806640625 : Int) * (1931830074089084434225 : Int) * (1918131365691932470656411050878348190891635715001774340491091737908563335972668197991241136213863246323813900179668031816722930417177600127521 : Int) = (51977278507585300948702478186214885111958194661050672400489842632094166253763092983542659827387436541704896568815766426025390625 : Int) * 5441666925576608536762118372448013539264337930527143638594494550094305354435713350194478190210186949398355492140977649 * 352489667582637634369329 := rfl
  have hBridge15 : (q11EdgeS001G015082P00LogP5 * (q11EdgeS001G015082P00LogY ^ 2)) = N3.frac (51977278507585300948702478186214885111958194661050672400489842632094166253763092983542659827387436541704896568815766426025390625) (1918131365691932470656411050878348190891635715001774340491091737908563335972668197991241136213863246323813900179668031816722930417177600127521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1918131365691932470656411050878348190891635715001774340491091737908563335972668197991241136213863246323813900179668031816722930417177600127521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918131365691932470656411050878348190891635715001774340491091737908563335972668197991241136213863246323813900179668031816722930417177600127521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51977278507585300948702478186214885111958194661050672400489842632094166253763092983542659827387436541704896568815766426025390625 : Int) * 1918131365691932470656411050878348190891635715001774340491091737908563335972668197991241136213863246323813900179668031816722930417177600127521 = (51977278507585300948702478186214885111958194661050672400489842632094166253763092983542659827387436541704896568815766426025390625 : Int) * 1918131365691932470656411050878348190891635715001774340491091737908563335972668197991241136213863246323813900179668031816722930417177600127521 := rfl
  have hBridge19 : (q11EdgeS001G015082P00LogP5 * (q11EdgeS001G015082P00LogY ^ 2)) = q11EdgeS001G015082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P00LogY ^ 2) 5 q11EdgeS001G015082P00LogP5 q11EdgeS001G015082P00LogP6 q11EdgeS001G015082P00LogP5_exact hBridge19
def q11EdgeS001G015082P00LogPositive : QI := ⟨((843670081023 : Rat) / 549755813888), ((1647793127 : Rat) / 1073741824)⟩
theorem q11EdgeS001G015082P00LogPositive_exact : logPos q11EdgeS001G015082P00LogArgument q11EdgeS001G015082P00LogK = q11EdgeS001G015082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G015082P00LogArgument q11EdgeS001G015082P00LogK q11EdgeS001G015082P00LogDown q11EdgeS001G015082P00LogUp q11EdgeS001G015082P00LogY q11EdgeS001G015082P00LogH0 q11EdgeS001G015082P00LogP6 q11EdgeS001G015082P00LogPositive
    q11EdgeS001G015082P00LogDown_exact q11EdgeS001G015082P00LogUp_exact q11EdgeS001G015082P00LogY_exact q11EdgeS001G015082P00LogH0_exact q11EdgeS001G015082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P00LogDown = N3.frac (318830495879) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G015082P00LogUp = N3.frac (1275321983517) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G015082P00LogY = N3.frac (43952588935) (593708402823) := rfl
  have hBridge7 : q11EdgeS001G015082P00LogH0 = N3.frac (15547271956186614850789984191678469526860356119887175817471963676419443083619618888199787474889876052777991645664650324) (15518827898866624345580856099203594167531630394466298524880595568787463418205552887591660023932755374210124922031676999) := rfl
  have hBridge8 : q11EdgeS001G015082P00LogP6 = N3.frac (51977278507585300948702478186214885111958194661050672400489842632094166253763092983542659827387436541704896568815766426025390625) (1918131365691932470656411050878348190891635715001774340491091737908563335972668197991241136213863246323813900179668031816722930417177600127521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (318830495879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318830495878 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G015082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (593708402823 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 593708402822 rfl
  have hInt15 : (0 : Int) * 593708402823 ≤ (43952588935 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43952588935 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G015082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15518827898866624345580856099203594167531630394466298524880595568787463418205552887591660023932755374210124922031676999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9213658525521116512116337672863163935506282565831747554707579321929816136768358905601700127824334148375862952654734355288515768177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43952588935 : Int) * (15547271956186614850789984191678469526860356119887175817471963676419443083619618888199787474889876052777991645664650324 : Int) * (9213658525521116512116337672863163935506282565831747554707579321929816136768358905601700127824334148375862952654734355288515768177 : Int) = (683342853350923612685938535191992018804017173685112617283417810356915134495961940894406981038196356540851431616762550551286564940 : Int) * 593708402823 * 15518827898866624345580856099203594167531630394466298524880595568787463418205552887591660023932755374210124922031676999 := rfl
  have hBridge21 : (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogH0) = N3.frac (683342853350923612685938535191992018804017173685112617283417810356915134495961940894406981038196356540851431616762550551286564940) (9213658525521116512116337672863163935506282565831747554707579321929816136768358905601700127824334148375862952654734355288515768177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (9213658525521116512116337672863163935506282565831747554707579321929816136768358905601700127824334148375862952654734355288515768177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9213658525521116512116337672863163935506282565831747554707579321929816136768358905601700127824334148375862952654734355288515768177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (683342853350923612685938535191992018804017173685112617283417810356915134495961940894406981038196356540851431616762550551286564940 : Int) * (9213658525521116512116337672863163935506282565831747554707579321929816136768358905601700127824334148375862952654734355288515768177 : Int) = (1366685706701847225371877070383984037608034347370225234566835620713830268991923881788813962076392713081702863233525101102573129880 : Int) * 1 * 9213658525521116512116337672863163935506282565831747554707579321929816136768358905601700127824334148375862952654734355288515768177 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogH0)) = N3.frac (1366685706701847225371877070383984037608034347370225234566835620713830268991923881788813962076392713081702863233525101102573129880) (9213658525521116512116337672863163935506282565831747554707579321929816136768358905601700127824334148375862952654734355288515768177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1918131365691932470656411050878348190891635715001774340491091737908563335972668197991241136213863246323813900179668031816722930417177600127521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1138810709529656965409790119422351095686744556623647064304030253173264460614869577011105311924988533325453376945557059908258518079902678055242654036391783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43952588935 : Int) * (51977278507585300948702478186214885111958194661050672400489842632094166253763092983542659827387436541704896568815766426025390625 : Int) * (1138810709529656965409790119422351095686744556623647064304030253173264460614869577011105311924988533325453376945557059908258518079902678055242654036391783 : Int) = (2284535956203907012046585545334507228904149982841871859224079745851273327563198122779833247429698053300953302965851321470068080013427734375 : Int) * 593708402823 * 1918131365691932470656411050878348190891635715001774340491091737908563335972668197991241136213863246323813900179668031816722930417177600127521 := rfl
  have hBridge31 : (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogP6) = N3.frac (2284535956203907012046585545334507228904149982841871859224079745851273327563198122779833247429698053300953302965851321470068080013427734375) (1138810709529656965409790119422351095686744556623647064304030253173264460614869577011105311924988533325453376945557059908258518079902678055242654036391783) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (593708402823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (43952588935 : Int) * (43952588935 : Int) * (352489667582637634369329 : Int) = (1931830074089084434225 : Int) * 593708402823 * 593708402823 := rfl
  have hBridge36 : (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) = N3.frac (1931830074089084434225) (352489667582637634369329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G015082P00LogY ^ 2) = (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogY) := pow_two q11EdgeS001G015082P00LogY
  have hBridge38 : (q11EdgeS001G015082P00LogY ^ 2) = N3.frac (1931830074089084434225) (352489667582637634369329) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 352489667582637634369329 - (1931830074089084434225 : Int) * 1) * (352489667582637634369329 : Int) = (350557837508548549935104 : Int) * 1 * 352489667582637634369329 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G015082P00LogY ^ 2)) = N3.frac (350557837508548549935104) (352489667582637634369329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1138810709529656965409790119422351095686744556623647064304030253173264460614869577011105311924988533325453376945557059908258518079902678055242654036391783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (352489667582637634369329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1132569423671686802554719684122927622659965710758262015983514740925899981930754615034461504810350936773888944413391096884428777841602750982365471423070208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (350557837508548549935104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2284535956203907012046585545334507228904149982841871859224079745851273327563198122779833247429698053300953302965851321470068080013427734375 : Int) * 352489667582637634369329 * (1132569423671686802554719684122927622659965710758262015983514740925899981930754615034461504810350936773888944413391096884428777841602750982365471423070208 : Int) = (2284535956203907012046585545334507228904149982841871859224079745851273327563198122779833247429698053300953302965851321470068080013427734375 : Int) * 1138810709529656965409790119422351095686744556623647064304030253173264460614869577011105311924988533325453376945557059908258518079902678055242654036391783 * (350557837508548549935104 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogP6) / ((1 : Rat) - (q11EdgeS001G015082P00LogY ^ 2))) = N3.frac (2284535956203907012046585545334507228904149982841871859224079745851273327563198122779833247429698053300953302965851321470068080013427734375) (1132569423671686802554719684122927622659965710758262015983514740925899981930754615034461504810350936773888944413391096884428777841602750982365471423070208) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1132569423671686802554719684122927622659965710758262015983514740925899981930754615034461504810350936773888944413391096884428777841602750982365471423070208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (566284711835843401277359842061463811329982855379131007991757370462949990965377307517230752405175468386944472206695548442214388920801375491182735711535104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2284535956203907012046585545334507228904149982841871859224079745851273327563198122779833247429698053300953302965851321470068080013427734375 : Int) * (566284711835843401277359842061463811329982855379131007991757370462949990965377307517230752405175468386944472206695548442214388920801375491182735711535104 : Int) = (2284535956203907012046585545334507228904149982841871859224079745851273327563198122779833247429698053300953302965851321470068080013427734375 : Int) * 1 * 1132569423671686802554719684122927622659965710758262015983514740925899981930754615034461504810350936773888944413391096884428777841602750982365471423070208 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogP6) / ((1 : Rat) - (q11EdgeS001G015082P00LogY ^ 2)))) = N3.frac (2284535956203907012046585545334507228904149982841871859224079745851273327563198122779833247429698053300953302965851321470068080013427734375) (566284711835843401277359842061463811329982855379131007991757370462949990965377307517230752405175468386944472206695548442214388920801375491182735711535104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G015082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G015082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G015082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G015082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1275321983517 : Int) * 274877906944 - (318830495879 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G015082P00LogUp - q11EdgeS001G015082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1275321983516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (318830495879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1275321983516 : Int) = (1 : Int) * 1099511627776 * (318830495879 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G015082P00LogUp - q11EdgeS001G015082P00LogDown) / q11EdgeS001G015082P00LogDown) = N3.frac (1) (1275321983516) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9213658525521116512116337672863163935506282565831747554707579321929816136768358905601700127824334148375862952654734355288515768177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (566284711835843401277359842061463811329982855379131007991757370462949990965377307517230752405175468386944472206695548442214388920801375491182735711535104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6229131830194277414050958262676101924629811409170441087909331075092449900619150382689538276456930152256389194273651032864358278128815130403010092826886144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1366685706701847225371877070383984037608034347370225234566835620713830268991923881788813962076392713081702863233525101102573129880 : Int) * 566284711835843401277359842061463811329982855379131007991757370462949990965377307517230752405175468386944472206695548442214388920801375491182735711535104 - (2284535956203907012046585545334507228904149982841871859224079745851273327563198122779833247429698053300953302965851321470068080013427734375 : Int) * 9213658525521116512116337672863163935506282565831747554707579321929816136768358905601700127824334148375862952654734355288515768177) * (6229131830194277414050958262676101924629811409170441087909331075092449900619150382689538276456930152256389194273651032864358278128815130403010092826886144 : Int) = (923983172797941587458695899081532442442472704511331897842944734488875373986875045797199502817704710538833044758885926234485584946043026311380093752729235 : Int) * 9213658525521116512116337672863163935506282565831747554707579321929816136768358905601700127824334148375862952654734355288515768177 * 566284711835843401277359842061463811329982855379131007991757370462949990965377307517230752405175468386944472206695548442214388920801375491182735711535104 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogP6) / ((1 : Rat) - (q11EdgeS001G015082P00LogY ^ 2))))) = N3.frac (923983172797941587458695899081532442442472704511331897842944734488875373986875045797199502817704710538833044758885926234485584946043026311380093752729235) (6229131830194277414050958262676101924629811409170441087909331075092449900619150382689538276456930152256389194273651032864358278128815130403010092826886144) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G015082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6229131830194277414050958262676101924629811409170441087909331075092449900619150382689538276456930152256389194273651032864358278128815130403010092826886144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2970281519982470232987860804880190813364892677865238708452859437509751272496771994919556749561753345611757847916436687881640566887290539933686300672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((923983172797941587458695899081532442442472704511331897842944734488875373986875045797199502817704710538833044758885926234485584946043026311380093752729235 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6229131830194277414050958262676101924629811409170441087909331075092449900619150382689538276456930152256389194273651032864358278128815130403010092826886144) * (2970281519982470232987860804880190813364892677865238708452859437509751272496771994919556749561753345611757847916436687881640566887290539933686300672000000000000000000000 : Int) = (4558274032434793649171714988180068942518697098819973269512421344653032361395852075708899578235417702314800233795029728845591457019024018644193161209071795206831525915823 : Int) * 6229131830194277414050958262676101924629811409170441087909331075092449900619150382689538276456930152256389194273651032864358278128815130403010092826886144 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogP6) / ((1 : Rat) - (q11EdgeS001G015082P00LogY ^ 2))))) + ((q11EdgeS001G015082P00LogK : Rat) * L2.lo)) = N3.frac (4558274032434793649171714988180068942518697098819973269512421344653032361395852075708899578235417702314800233795029728845591457019024018644193161209071795206831525915823) (2970281519982470232987860804880190813364892677865238708452859437509751272496771994919556749561753345611757847916436687881640566887290539933686300672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9213658525521116512116337672863163935506282565831747554707579321929816136768358905601700127824334148375862952654734355288515768177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (566284711835843401277359842061463811329982855379131007991757370462949990965377307517230752405175468386944472206695548442214388920801375491182735711535104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (889875975742039630578708323239443132089973058452920155415618725013207128659878626098505468065275736036627027753378718980622611161259304343287156118126592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1366685706701847225371877070383984037608034347370225234566835620713830268991923881788813962076392713081702863233525101102573129880 : Int) * 566284711835843401277359842061463811329982855379131007991757370462949990965377307517230752405175468386944472206695548442214388920801375491182735711535104 + (2284535956203907012046585545334507228904149982841871859224079745851273327563198122779833247429698053300953302965851321470068080013427734375 : Int) * 9213658525521116512116337672863163935506282565831747554707579321929816136768358905601700127824334148375862952654734355288515768177) * (889875975742039630578708323239443132089973058452920155415618725013207128659878626098505468065275736036627027753378718980622611161259304343287156118126592 : Int) = (131997596113998835321390340719399638189210009095766827020366750809968329105897681972915127596629409552896642588008363886735833382159338258448627023269355 : Int) * 9213658525521116512116337672863163935506282565831747554707579321929816136768358905601700127824334148375862952654734355288515768177 * 566284711835843401277359842061463811329982855379131007991757370462949990965377307517230752405175468386944472206695548442214388920801375491182735711535104 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogP6) / ((1 : Rat) - (q11EdgeS001G015082P00LogY ^ 2))))) = N3.frac (131997596113998835321390340719399638189210009095766827020366750809968329105897681972915127596629409552896642588008363886735833382159338258448627023269355) (889875975742039630578708323239443132089973058452920155415618725013207128659878626098505468065275736036627027753378718980622611161259304343287156118126592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (889875975742039630578708323239443132089973058452920155415618725013207128659878626098505468065275736036627027753378718980622611161259304343287156118126592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1275321983516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6229131830194277414050958262676101924629811409170441087909331075092449900619150382689538276456930152256389194273651032864358278128815130403010092826886144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((131997596113998835321390340719399638189210009095766827020366750809968329105897681972915127596629409552896642588008363886735833382159338258448627023269355 : Int) * 1275321983516 + (1 : Int) * 889875975742039630578708323239443132089973058452920155415618725013207128659878626098505468065275736036627027753378718980622611161259304343287156118126592) * (6229131830194277414050958262676101924629811409170441087909331075092449900619150382689538276456930152256389194273651032864358278128815130403010092826886144 : Int) = (923983172802876207364831214626551853461203690944536135173264959510792793564540410289021918067528338357257629268546589530490775031729581004362854893461869 : Int) * 889875975742039630578708323239443132089973058452920155415618725013207128659878626098505468065275736036627027753378718980622611161259304343287156118126592 * 1275321983516 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogP6) / ((1 : Rat) - (q11EdgeS001G015082P00LogY ^ 2))))) + ((q11EdgeS001G015082P00LogUp - q11EdgeS001G015082P00LogDown) / q11EdgeS001G015082P00LogDown)) = N3.frac (923983172802876207364831214626551853461203690944536135173264959510792793564540410289021918067528338357257629268546589530490775031729581004362854893461869) (6229131830194277414050958262676101924629811409170441087909331075092449900619150382689538276456930152256389194273651032864358278128815130403010092826886144) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G015082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6229131830194277414050958262676101924629811409170441087909331075092449900619150382689538276456930152256389194273651032864358278128815130403010092826886144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2970281519982470232987860804880190813364892677865238708452859437509751272496771994919556749561753345611757847916436687881640566887290539933686300672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((923983172802876207364831214626551853461203690944536135173264959510792793564540410289021918067528338357257629268546589530490775031729581004362854893461869 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6229131830194277414050958262676101924629811409170441087909331075092449900619150382689538276456930152256389194273651032864358278128815130403010092826886144) * (2970281519982470232987860804880190813364892677865238708452859437509751272496771994919556749561753345611757847916436687881640566887290539933686300672000000000000000000000 : Int) = (4558274032437146659310509686516387895959760456630259048120543144045855724582442283114947072671234433092447090609688143495801822540566499474724986130198286877824386798417 : Int) * 6229131830194277414050958262676101924629811409170441087909331075092449900619150382689538276456930152256389194273651032864358278128815130403010092826886144 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogP6) / ((1 : Rat) - (q11EdgeS001G015082P00LogY ^ 2))))) + ((q11EdgeS001G015082P00LogUp - q11EdgeS001G015082P00LogDown) / q11EdgeS001G015082P00LogDown)) + ((q11EdgeS001G015082P00LogK : Rat) * L2.hi)) = N3.frac (4558274032437146659310509686516387895959760456630259048120543144045855724582442283114947072671234433092447090609688143495801822540566499474724986130198286877824386798417) (2970281519982470232987860804880190813364892677865238708452859437509751272496771994919556749561753345611757847916436687881640566887290539933686300672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2970281519982470232987860804880190813364892677865238708452859437509751272496771994919556749561753345611757847916436687881640566887290539933686300672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1687340162046 : Int) * 2970281519982470232987860804880190813364892677865238708452859437509751272496771994919556749561753345611757847916436687881640566887290539933686300672000000000000000000000 ≤ (4558274032434793649171714988180068942518697098819973269512421344653032361395852075708899578235417702314800233795029728845591457019024018644193161209071795206831525915823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1990875770350995533971048150117070841706778671091553270858202772900458337720989855322049939005678130005998704221245668538517868728718581130951111001845655100475884699648 rfl
  have hInt114 : (4558274032434793649171714988180068942518697098819973269512421344653032361395852075708899578235417702314800233795029728845591457019024018644193161209071795206831525915823 : Int) * 1099511627776 < ((1687340162046 : Int)+1) * 2970281519982470232987860804880190813364892677865238708452859437509751272496771994919556749561753345611757847916436687881640566887290539933686300672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 979405749631474699016812654763119971658114006773685437594656664609292934775782139597506810556075215605759143695191019343122698158571958802735189670154344899524115300351 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogP6) / ((1 : Rat) - (q11EdgeS001G015082P00LogY ^ 2))))) + ((q11EdgeS001G015082P00LogK : Rat) * L2.lo))) = N3.frac (1687340162046) 1099511627776 := root129_rdn_cert (1687340162046 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2970281519982470232987860804880190813364892677865238708452859437509751272496771994919556749561753345611757847916436687881640566887290539933686300672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1687340162048 : Int)-1) * 2970281519982470232987860804880190813364892677865238708452859437509751272496771994919556749561753345611757847916436687881640566887290539933686300672000000000000000000000 < (4558274032437146659310509686516387895959760456630259048120543144045855724582442283114947072671234433092447090609688143495801822540566499474724986130198286877824386798417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1607756258248115755428118943141209054677525426385873826878687845121340425308949053893649602789178635569312685773173636075997594152751259996896479099312366196520850030591 rfl
  have hInt118 : (4558274032437146659310509686516387895959760456630259048120543144045855724582442283114947072671234433092447090609688143495801822540566499474724986130198286877824386798417 : Int) * 1099511627776 ≤ (1687340162048 : Int) * 2970281519982470232987860804880190813364892677865238708452859437509751272496771994919556749561753345611757847916436687881640566887290539933686300672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1362525261734354477559741861738981758687367251479364881574171592388410847187822941025907146772574710042445162143263051805642972734539279936789821572687633803479149969408 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogP6) / ((1 : Rat) - (q11EdgeS001G015082P00LogY ^ 2))))) + ((q11EdgeS001G015082P00LogUp - q11EdgeS001G015082P00LogDown) / q11EdgeS001G015082P00LogDown)) + ((q11EdgeS001G015082P00LogK : Rat) * L2.hi))) = N3.frac (1687340162048) 1099511627776 := root129_rup_cert (1687340162048 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G015082P00LogPositive.lo = N3.frac (843670081023) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G015082P00LogPositive.hi = N3.frac (1647793127) (1073741824) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1687340162046 : Int) * 549755813888 = (843670081023 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogP6) / ((1 : Rat) - (q11EdgeS001G015082P00LogY ^ 2))))) + ((q11EdgeS001G015082P00LogK : Rat) * L2.lo))) = q11EdgeS001G015082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1687340162048 : Int) * 1073741824 = (1647793127 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G015082P00LogY * q11EdgeS001G015082P00LogP6) / ((1 : Rat) - (q11EdgeS001G015082P00LogY ^ 2))))) + ((q11EdgeS001G015082P00LogUp - q11EdgeS001G015082P00LogDown) / q11EdgeS001G015082P00LogDown)) + ((q11EdgeS001G015082P00LogK : Rat) * L2.hi))) = q11EdgeS001G015082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G015082P00LogValue : QI := ⟨((843670081023 : Rat) / 549755813888), ((1647793127 : Rat) / 1073741824)⟩
theorem q11EdgeS001G015082P00LogValue_exact : logI q11EdgeS001G015082P00LogArgument = q11EdgeS001G015082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G015082P00LogArgument q11EdgeS001G015082P00LogK q11EdgeS001G015082P00LogPositive q11EdgeS001G015082P00LogValue q11EdgeS001G015082P00LogK_exact q11EdgeS001G015082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P00LogArgument = N3.frac (116411103420320476872890857861166195653064481) (25090793436335922336315924129178512025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25090793436335922336315924129178512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25090793436335922336315924129178512024999999 rfl
  have hInt7 : (0 : Int) * 25090793436335922336315924129178512025000000 < (116411103420320476872890857861166195653064481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116411103420320476872890857861166195653064480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G015082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082P00LogPositive.lo = N3.frac (843670081023) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G015082P00LogPositive.hi = N3.frac (1647793127) (1073741824) := rfl
  have hBridge11 : q11EdgeS001G015082P00LogValue.lo = N3.frac (843670081023) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G015082P00LogValue.hi = N3.frac (1647793127) (1073741824) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (843670081023 : Int) * 549755813888 = (843670081023 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G015082P00LogPositive.lo = q11EdgeS001G015082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1647793127 : Int) * 1073741824 = (1647793127 : Int) * 1073741824 := rfl
  have hBridge20 : q11EdgeS001G015082P00LogPositive.hi = q11EdgeS001G015082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G015082P00AtanMagnitude : Rat := ((1197596637747635583799 : Rat) / 54188647850000000000)
def q11EdgeS001G015082P00AtanReduced : Rat := ((54188647850000000000 : Rat) / 1197596637747635583799)
def q11EdgeS001G015082P00AtanRatio : Rat := ((54188647850000000000 : Rat) / 1197596637747635583799)
def q11EdgeS001G015082P00AtanDown : Rat := ((49750514093 : Rat) / 1099511627776)
def q11EdgeS001G015082P00AtanUp : Rat := ((24875257047 : Rat) / 549755813888)
def q11EdgeS001G015082P00AtanIndex : Nat := 0
theorem q11EdgeS001G015082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G015082P00AtanArgument = q11EdgeS001G015082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G015082P00AtanArgument = N3.frac (1197596637747635583799) (54188647850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54188647850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54188647849999999999 rfl
  have hInt5 : (0 : Int) * 54188647850000000000 ≤ (1197596637747635583799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1197596637747635583799 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G015082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G015082P00AtanMagnitude = N3.frac (1197596637747635583799) (54188647850000000000) := rfl
  have hInt8 : (54188647850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54188647850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1197596637747635583799 : Int) * 54188647850000000000 = (1197596637747635583799 : Int) * 54188647850000000000 := rfl
  have hBridge11 : q11EdgeS001G015082P00AtanArgument = q11EdgeS001G015082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G015082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G015082P00AtanMagnitude = q11EdgeS001G015082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G015082P00AtanMagnitude = N3.frac (1197596637747635583799) (54188647850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (54188647850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54188647849999999999 rfl
  have hInt5 : (1 : Int) * 54188647850000000000 < (1197596637747635583799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1143407989897635583798 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G015082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (54188647850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1197596637747635583799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1197596637747635583799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 54188647850000000000 * (1197596637747635583799 : Int) = (54188647850000000000 : Int) * 1 * (1197596637747635583799 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G015082P00AtanMagnitude) = N3.frac (54188647850000000000) (1197596637747635583799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G015082P00AtanReduced = N3.frac (54188647850000000000) (1197596637747635583799) := rfl
  have hInt14 : (1197596637747635583799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1197596637747635583799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (54188647850000000000 : Int) * 1197596637747635583799 = (54188647850000000000 : Int) * 1197596637747635583799 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G015082P00AtanMagnitude) = q11EdgeS001G015082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G015082P00AtanIndex_exact : atIdx q11EdgeS001G015082P00AtanReduced = q11EdgeS001G015082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G015082P00AtanReduced = N3.frac (54188647850000000000) (1197596637747635583799) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1197596637747635583799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197596637747635583798 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (54188647850000000000 : Int) * 8 < (1 : Int) * 1197596637747635583799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 764087454947635583798 rfl
  have hBridge13 : q11EdgeS001G015082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G015082P00AtanIndex]
theorem q11EdgeS001G015082P00AtanRatio_exact : (q11EdgeS001G015082P00AtanReduced - (q11EdgeS001G015082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G015082P00AtanReduced * ((q11EdgeS001G015082P00AtanIndex : Rat) / 4)) = q11EdgeS001G015082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G015082P00AtanReduced = N3.frac (54188647850000000000) (1197596637747635583799) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G015082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G015082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G015082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G015082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1197596637747635583799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1197596637747635583799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((54188647850000000000 : Int) * 1 - (0 : Int) * 1197596637747635583799) * (1197596637747635583799 : Int) = (54188647850000000000 : Int) * 1197596637747635583799 * 1 := rfl
  have hBridge16 : (q11EdgeS001G015082P00AtanReduced - ((q11EdgeS001G015082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (54188647850000000000) (1197596637747635583799) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1197596637747635583799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54188647850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1197596637747635583799 * 1 := rfl
  have hBridge22 : (q11EdgeS001G015082P00AtanReduced * ((q11EdgeS001G015082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G015082P00AtanReduced * ((q11EdgeS001G015082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1197596637747635583799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1197596637747635583799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (54188647850000000000 : Int) * 1 * (1197596637747635583799 : Int) = (54188647850000000000 : Int) * 1197596637747635583799 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082P00AtanReduced - ((q11EdgeS001G015082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082P00AtanReduced * ((q11EdgeS001G015082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (54188647850000000000) (1197596637747635583799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G015082P00AtanRatio = N3.frac (54188647850000000000) (1197596637747635583799) := rfl
  have hInt35 : (1197596637747635583799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1197596637747635583799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (54188647850000000000 : Int) * 1197596637747635583799 = (54188647850000000000 : Int) * 1197596637747635583799 := rfl
  have hBridge38 : ((q11EdgeS001G015082P00AtanReduced - ((q11EdgeS001G015082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082P00AtanReduced * ((q11EdgeS001G015082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G015082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G015082P00AtanDown_exact : rdn q11EdgeS001G015082P00AtanRatio = q11EdgeS001G015082P00AtanDown := by
  have hBridge1 : q11EdgeS001G015082P00AtanRatio = N3.frac (54188647850000000000) (1197596637747635583799) := rfl
  have hInt2 : 0 < (1197596637747635583799 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (49750514093 : Int) * 1197596637747635583799 ≤ (54188647850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 540782792379568020693 rfl
  have hInt4 : (54188647850000000000 : Int) * 1099511627776 < ((49750514093 : Int)+1) * 1197596637747635583799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 656813845368067563105 rfl
  have hBridge5 : (rdn q11EdgeS001G015082P00AtanRatio) = N3.frac (49750514093) 1099511627776 := root129_rdn_cert (49750514093 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082P00AtanDown = N3.frac (49750514093) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49750514093 : Int) * 1099511627776 = (49750514093 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G015082P00AtanRatio) = q11EdgeS001G015082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G015082P00AtanUp_exact : rup q11EdgeS001G015082P00AtanRatio = q11EdgeS001G015082P00AtanUp := by
  have hBridge1 : q11EdgeS001G015082P00AtanRatio = N3.frac (54188647850000000000) (1197596637747635583799) := rfl
  have hInt2 : 0 < (1197596637747635583799 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((49750514094 : Int)-1) * 1197596637747635583799 < (54188647850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 540782792379568020692 rfl
  have hInt4 : (54188647850000000000 : Int) * 1099511627776 ≤ (49750514094 : Int) * 1197596637747635583799 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 656813845368067563106 rfl
  have hBridge5 : (rup q11EdgeS001G015082P00AtanRatio) = N3.frac (49750514094) 1099511627776 := root129_rup_cert (49750514094 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082P00AtanUp = N3.frac (24875257047) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49750514094 : Int) * 549755813888 = (24875257047 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G015082P00AtanRatio) = q11EdgeS001G015082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G015082P00AtanH0 : Rat := ((1277342435906803986137032595588121352085956550180822890974437853952874020861437333500722008692049082698367481091625504685419 : Rat) / (495 * 2 ^ 400))
def q11EdgeS001G015082P00AtanH1 : Rat := ((352005551474167304414425687775387428453902951432163309306625314793401626444657150851238030798099149 : Rat) / (495 * 2 ^ 320))
def q11EdgeS001G015082P00AtanH2 : Rat := ((174662465435918665889843830819275683827313022909762155871937984111069270459 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G015082P00AtanH3 : Rat := ((144458646427900014253032936806709886775969838421039 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G015082P00AtanH4 : Rat := ((13275907992888260797254095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G015082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082P00AtanP1 : Rat := ((2475113652517791612649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G015082P00AtanP2 : Rat := ((6126187592879963282985379722425652056797201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G015082P00AtanP3 : Rat := ((15163010549022303672083464325956610070345033958982438447739395449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G015082P00AtanP4 : Rat := ((37530174423156398756055571325267275019815408820206269895719651936971931626026041434401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G015082P00AtanP5 : Rat := ((92891447096128437029833367298470076781154873344309766038206149860013091147233286644292166316040186935338249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G015082P00AtanP6 : Rat := ((229916888909761663031166510219678912731749404907817031359665492693598944880362993867494157711646127692187907126815561036001911601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G015082P00AtanH6_exact : hsum (-q11EdgeS001G015082P00AtanDown ^ 2) 6 0 = q11EdgeS001G015082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G015082P00AtanDown = N3.frac (49750514093) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49750514093 : Int) * (49750514093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2475113652517791612649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P00AtanDown ^ 2) = (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) := pow_two q11EdgeS001G015082P00AtanDown
  have hBridge8 : (q11EdgeS001G015082P00AtanDown ^ 2) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P00AtanDown ^ 2)) = N3.frac (-2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G015082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G015082P00AtanH5_exact : hsum (-q11EdgeS001G015082P00AtanDown ^ 2) 5 1 = q11EdgeS001G015082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G015082P00AtanDown = N3.frac (49750514093) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49750514093 : Int) * (49750514093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2475113652517791612649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P00AtanDown ^ 2) = (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) := pow_two q11EdgeS001G015082P00AtanDown
  have hBridge8 : (q11EdgeS001G015082P00AtanDown ^ 2) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P00AtanDown ^ 2)) = N3.frac (-2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2475113652517791612649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P00AtanDown ^ 2)) * q11EdgeS001G015082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082P00AtanDown ^ 2)) * q11EdgeS001G015082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082P00AtanDown ^ 2)) * q11EdgeS001G015082P00AtanH6)) = q11EdgeS001G015082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P00AtanDown ^ 2) 5 0 q11EdgeS001G015082P00AtanH6 q11EdgeS001G015082P00AtanH5 q11EdgeS001G015082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d3727c90838bd921 : q11EdgeS001G015082P00AtanH4 = N3.frac (13275907992888260797254095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G015082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P00AtanH4_exact : hsum (-q11EdgeS001G015082P00AtanDown ^ 2) 4 2 = q11EdgeS001G015082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G015082P00AtanDown = N3.frac (49750514093) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49750514093 : Int) * (49750514093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2475113652517791612649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P00AtanDown ^ 2) = (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) := pow_two q11EdgeS001G015082P00AtanDown
  have hBridge8 : (q11EdgeS001G015082P00AtanDown ^ 2) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P00AtanDown ^ 2)) = N3.frac (-2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P00AtanH4 = N3.frac (13275907992888260797254095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d3727c90838bd921
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2475113652517791612649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2475113652517791612649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P00AtanDown ^ 2)) * q11EdgeS001G015082P00AtanH5) = N3.frac (-2475113652517791612649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2475113652517791612649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13275907992888260797254095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082P00AtanDown ^ 2)) * q11EdgeS001G015082P00AtanH5)) = N3.frac (13275907992888260797254095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13275907992888260797254095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13275907992888260797254095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082P00AtanDown ^ 2)) * q11EdgeS001G015082P00AtanH5)) = q11EdgeS001G015082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P00AtanDown ^ 2) 4 1 q11EdgeS001G015082P00AtanH5 q11EdgeS001G015082P00AtanH4 q11EdgeS001G015082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_357ba6d761743272 : q11EdgeS001G015082P00AtanH3 = N3.frac (144458646427900014253032936806709886775969838421039) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G015082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P00AtanH3_exact : hsum (-q11EdgeS001G015082P00AtanDown ^ 2) 3 3 = q11EdgeS001G015082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G015082P00AtanDown = N3.frac (49750514093) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49750514093 : Int) * (49750514093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2475113652517791612649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P00AtanDown ^ 2) = (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) := pow_two q11EdgeS001G015082P00AtanDown
  have hBridge8 : (q11EdgeS001G015082P00AtanDown ^ 2) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P00AtanDown ^ 2)) = N3.frac (-2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P00AtanH3 = N3.frac (144458646427900014253032936806709886775969838421039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_357ba6d761743272
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P00AtanH4 = N3.frac (13275907992888260797254095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d3727c90838bd921
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2475113652517791612649 : Int) * (13275907992888260797254095 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-32859381122767807018837376028876024281069047655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P00AtanDown ^ 2)) * q11EdgeS001G015082P00AtanH4) = N3.frac (-32859381122767807018837376028876024281069047655) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-32859381122767807018837376028876024281069047655 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144458646427900014253032936806709886775969838421039 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082P00AtanDown ^ 2)) * q11EdgeS001G015082P00AtanH4)) = N3.frac (144458646427900014253032936806709886775969838421039) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144458646427900014253032936806709886775969838421039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144458646427900014253032936806709886775969838421039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082P00AtanDown ^ 2)) * q11EdgeS001G015082P00AtanH4)) = q11EdgeS001G015082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P00AtanDown ^ 2) 3 2 q11EdgeS001G015082P00AtanH4 q11EdgeS001G015082P00AtanH3 q11EdgeS001G015082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8da94ef09f9b0f4b : q11EdgeS001G015082P00AtanH2 = N3.frac (174662465435918665889843830819275683827313022909762155871937984111069270459) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G015082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P00AtanH2_exact : hsum (-q11EdgeS001G015082P00AtanDown ^ 2) 2 4 = q11EdgeS001G015082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G015082P00AtanDown = N3.frac (49750514093) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49750514093 : Int) * (49750514093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2475113652517791612649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P00AtanDown ^ 2) = (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) := pow_two q11EdgeS001G015082P00AtanDown
  have hBridge8 : (q11EdgeS001G015082P00AtanDown ^ 2) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P00AtanDown ^ 2)) = N3.frac (-2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P00AtanH2 = N3.frac (174662465435918665889843830819275683827313022909762155871937984111069270459) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8da94ef09f9b0f4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P00AtanH3 = N3.frac (144458646427900014253032936806709886775969838421039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_357ba6d761743272
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2475113652517791612649 : Int) * (144458646427900014253032936806709886775969838421039 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-51078795428276547780524350854649847921576576184824196420205963380017473 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P00AtanDown ^ 2)) * q11EdgeS001G015082P00AtanH3) = N3.frac (-51078795428276547780524350854649847921576576184824196420205963380017473) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-51078795428276547780524350854649847921576576184824196420205963380017473 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174662465435918665889843830819275683827313022909762155871937984111069270459 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082P00AtanDown ^ 2)) * q11EdgeS001G015082P00AtanH3)) = N3.frac (174662465435918665889843830819275683827313022909762155871937984111069270459) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174662465435918665889843830819275683827313022909762155871937984111069270459 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174662465435918665889843830819275683827313022909762155871937984111069270459 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082P00AtanDown ^ 2)) * q11EdgeS001G015082P00AtanH3)) = q11EdgeS001G015082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P00AtanDown ^ 2) 2 3 q11EdgeS001G015082P00AtanH3 q11EdgeS001G015082P00AtanH2 q11EdgeS001G015082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4a01c8d508bf61a5 : q11EdgeS001G015082P00AtanH1 = N3.frac (352005551474167304414425687775387428453902951432163309306625314793401626444657150851238030798099149) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G015082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P00AtanH1_exact : hsum (-q11EdgeS001G015082P00AtanDown ^ 2) 1 5 = q11EdgeS001G015082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G015082P00AtanDown = N3.frac (49750514093) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49750514093 : Int) * (49750514093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2475113652517791612649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P00AtanDown ^ 2) = (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) := pow_two q11EdgeS001G015082P00AtanDown
  have hBridge8 : (q11EdgeS001G015082P00AtanDown ^ 2) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P00AtanDown ^ 2)) = N3.frac (-2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P00AtanH1 = N3.frac (352005551474167304414425687775387428453902951432163309306625314793401626444657150851238030798099149) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4a01c8d508bf61a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P00AtanH2 = N3.frac (174662465435918665889843830819275683827313022909762155871937984111069270459) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8da94ef09f9b0f4b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2475113652517791612649 : Int) * (174662465435918665889843830819275683827313022909762155871937984111069270459 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-432309452782859180752893742588670455543294756684397734636550497264628309148539902550713546435891 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P00AtanDown ^ 2)) * q11EdgeS001G015082P00AtanH2) = N3.frac (-432309452782859180752893742588670455543294756684397734636550497264628309148539902550713546435891) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-432309452782859180752893742588670455543294756684397734636550497264628309148539902550713546435891 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352005551474167304414425687775387428453902951432163309306625314793401626444657150851238030798099149 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082P00AtanDown ^ 2)) * q11EdgeS001G015082P00AtanH2)) = N3.frac (352005551474167304414425687775387428453902951432163309306625314793401626444657150851238030798099149) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352005551474167304414425687775387428453902951432163309306625314793401626444657150851238030798099149 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352005551474167304414425687775387428453902951432163309306625314793401626444657150851238030798099149 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082P00AtanDown ^ 2)) * q11EdgeS001G015082P00AtanH2)) = q11EdgeS001G015082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P00AtanDown ^ 2) 1 4 q11EdgeS001G015082P00AtanH2 q11EdgeS001G015082P00AtanH1 q11EdgeS001G015082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a35ac097b8dd859a : q11EdgeS001G015082P00AtanH0 = N3.frac (1277342435906803986137032595588121352085956550180822890974437853952874020861437333500722008692049082698367481091625504685419) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G015082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P00AtanH0_exact : hsum (-q11EdgeS001G015082P00AtanDown ^ 2) 0 6 = q11EdgeS001G015082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G015082P00AtanDown = N3.frac (49750514093) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49750514093 : Int) * (49750514093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2475113652517791612649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P00AtanDown ^ 2) = (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) := pow_two q11EdgeS001G015082P00AtanDown
  have hBridge8 : (q11EdgeS001G015082P00AtanDown ^ 2) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P00AtanDown ^ 2)) = N3.frac (-2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P00AtanH0 = N3.frac (1277342435906803986137032595588121352085956550180822890974437853952874020861437333500722008692049082698367481091625504685419) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a35ac097b8dd859a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P00AtanH1 = N3.frac (352005551474167304414425687775387428453902951432163309306625314793401626444657150851238030798099149) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4a01c8d508bf61a5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2475113652517791612649 : Int) * (352005551474167304414425687775387428453902951432163309306625314793401626444657150851238030798099149 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-871253746215765742647394553369525707247817269642747876738527534746552036899057840952441181619143862404589034884504535701 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P00AtanDown ^ 2)) * q11EdgeS001G015082P00AtanH1) = N3.frac (-871253746215765742647394553369525707247817269642747876738527534746552036899057840952441181619143862404589034884504535701) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-871253746215765742647394553369525707247817269642747876738527534746552036899057840952441181619143862404589034884504535701 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277342435906803986137032595588121352085956550180822890974437853952874020861437333500722008692049082698367481091625504685419 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082P00AtanDown ^ 2)) * q11EdgeS001G015082P00AtanH1)) = N3.frac (1277342435906803986137032595588121352085956550180822890974437853952874020861437333500722008692049082698367481091625504685419) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277342435906803986137032595588121352085956550180822890974437853952874020861437333500722008692049082698367481091625504685419 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277342435906803986137032595588121352085956550180822890974437853952874020861437333500722008692049082698367481091625504685419 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082P00AtanDown ^ 2)) * q11EdgeS001G015082P00AtanH1)) = q11EdgeS001G015082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P00AtanDown ^ 2) 0 5 q11EdgeS001G015082P00AtanH1 q11EdgeS001G015082P00AtanH0 q11EdgeS001G015082P00AtanH1_exact hBridge33
theorem q11EdgeS001G015082P00AtanP0_exact : (q11EdgeS001G015082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G015082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G015082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_04df92f053993911 : q11EdgeS001G015082P00AtanP1 = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G015082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P00AtanP1_exact : (q11EdgeS001G015082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G015082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G015082P00AtanP1 = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_04df92f053993911
  have hBridge2 : q11EdgeS001G015082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082P00AtanDown = N3.frac (49750514093) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49750514093 : Int) * (49750514093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2475113652517791612649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P00AtanDown ^ 2) = (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) := pow_two q11EdgeS001G015082P00AtanDown
  have hBridge10 : (q11EdgeS001G015082P00AtanDown ^ 2) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2475113652517791612649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2475113652517791612649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P00AtanP0 * (q11EdgeS001G015082P00AtanDown ^ 2)) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2475113652517791612649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2475113652517791612649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P00AtanP0 * (q11EdgeS001G015082P00AtanDown ^ 2)) = q11EdgeS001G015082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P00AtanDown ^ 2) 0 q11EdgeS001G015082P00AtanP0 q11EdgeS001G015082P00AtanP1 q11EdgeS001G015082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_548174e97796180c : q11EdgeS001G015082P00AtanP2 = N3.frac (6126187592879963282985379722425652056797201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G015082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P00AtanP2_exact : (q11EdgeS001G015082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G015082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G015082P00AtanP2 = N3.frac (6126187592879963282985379722425652056797201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_548174e97796180c
  have hBridge2 : q11EdgeS001G015082P00AtanP1 = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_04df92f053993911
  have hBridge3 : q11EdgeS001G015082P00AtanDown = N3.frac (49750514093) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49750514093 : Int) * (49750514093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2475113652517791612649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P00AtanDown ^ 2) = (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) := pow_two q11EdgeS001G015082P00AtanDown
  have hBridge10 : (q11EdgeS001G015082P00AtanDown ^ 2) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2475113652517791612649 : Int) * (2475113652517791612649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6126187592879963282985379722425652056797201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P00AtanP1 * (q11EdgeS001G015082P00AtanDown ^ 2)) = N3.frac (6126187592879963282985379722425652056797201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6126187592879963282985379722425652056797201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6126187592879963282985379722425652056797201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P00AtanP1 * (q11EdgeS001G015082P00AtanDown ^ 2)) = q11EdgeS001G015082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P00AtanDown ^ 2) 1 q11EdgeS001G015082P00AtanP1 q11EdgeS001G015082P00AtanP2 q11EdgeS001G015082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6d31fc80c5a94616 : q11EdgeS001G015082P00AtanP3 = N3.frac (15163010549022303672083464325956610070345033958982438447739395449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G015082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P00AtanP3_exact : (q11EdgeS001G015082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G015082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G015082P00AtanP3 = N3.frac (15163010549022303672083464325956610070345033958982438447739395449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6d31fc80c5a94616
  have hBridge2 : q11EdgeS001G015082P00AtanP2 = N3.frac (6126187592879963282985379722425652056797201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_548174e97796180c
  have hBridge3 : q11EdgeS001G015082P00AtanDown = N3.frac (49750514093) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49750514093 : Int) * (49750514093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2475113652517791612649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P00AtanDown ^ 2) = (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) := pow_two q11EdgeS001G015082P00AtanDown
  have hBridge10 : (q11EdgeS001G015082P00AtanDown ^ 2) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6126187592879963282985379722425652056797201 : Int) * (2475113652517791612649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (15163010549022303672083464325956610070345033958982438447739395449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P00AtanP2 * (q11EdgeS001G015082P00AtanDown ^ 2)) = N3.frac (15163010549022303672083464325956610070345033958982438447739395449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15163010549022303672083464325956610070345033958982438447739395449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (15163010549022303672083464325956610070345033958982438447739395449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P00AtanP2 * (q11EdgeS001G015082P00AtanDown ^ 2)) = q11EdgeS001G015082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P00AtanDown ^ 2) 2 q11EdgeS001G015082P00AtanP2 q11EdgeS001G015082P00AtanP3 q11EdgeS001G015082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_19a39e0d0a634bad : q11EdgeS001G015082P00AtanP4 = N3.frac (37530174423156398756055571325267275019815408820206269895719651936971931626026041434401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G015082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P00AtanP4_exact : (q11EdgeS001G015082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G015082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G015082P00AtanP4 = N3.frac (37530174423156398756055571325267275019815408820206269895719651936971931626026041434401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_19a39e0d0a634bad
  have hBridge2 : q11EdgeS001G015082P00AtanP3 = N3.frac (15163010549022303672083464325956610070345033958982438447739395449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6d31fc80c5a94616
  have hBridge3 : q11EdgeS001G015082P00AtanDown = N3.frac (49750514093) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49750514093 : Int) * (49750514093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2475113652517791612649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P00AtanDown ^ 2) = (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) := pow_two q11EdgeS001G015082P00AtanDown
  have hBridge10 : (q11EdgeS001G015082P00AtanDown ^ 2) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15163010549022303672083464325956610070345033958982438447739395449 : Int) * (2475113652517791612649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (37530174423156398756055571325267275019815408820206269895719651936971931626026041434401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P00AtanP3 * (q11EdgeS001G015082P00AtanDown ^ 2)) = N3.frac (37530174423156398756055571325267275019815408820206269895719651936971931626026041434401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37530174423156398756055571325267275019815408820206269895719651936971931626026041434401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (37530174423156398756055571325267275019815408820206269895719651936971931626026041434401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P00AtanP3 * (q11EdgeS001G015082P00AtanDown ^ 2)) = q11EdgeS001G015082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P00AtanDown ^ 2) 3 q11EdgeS001G015082P00AtanP3 q11EdgeS001G015082P00AtanP4 q11EdgeS001G015082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6dcf1fb1cb8276e2 : q11EdgeS001G015082P00AtanP5 = N3.frac (92891447096128437029833367298470076781154873344309766038206149860013091147233286644292166316040186935338249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G015082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P00AtanP5_exact : (q11EdgeS001G015082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G015082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G015082P00AtanP5 = N3.frac (92891447096128437029833367298470076781154873344309766038206149860013091147233286644292166316040186935338249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6dcf1fb1cb8276e2
  have hBridge2 : q11EdgeS001G015082P00AtanP4 = N3.frac (37530174423156398756055571325267275019815408820206269895719651936971931626026041434401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_19a39e0d0a634bad
  have hBridge3 : q11EdgeS001G015082P00AtanDown = N3.frac (49750514093) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49750514093 : Int) * (49750514093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2475113652517791612649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P00AtanDown ^ 2) = (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) := pow_two q11EdgeS001G015082P00AtanDown
  have hBridge10 : (q11EdgeS001G015082P00AtanDown ^ 2) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37530174423156398756055571325267275019815408820206269895719651936971931626026041434401 : Int) * (2475113652517791612649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (92891447096128437029833367298470076781154873344309766038206149860013091147233286644292166316040186935338249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P00AtanP4 * (q11EdgeS001G015082P00AtanDown ^ 2)) = N3.frac (92891447096128437029833367298470076781154873344309766038206149860013091147233286644292166316040186935338249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92891447096128437029833367298470076781154873344309766038206149860013091147233286644292166316040186935338249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (92891447096128437029833367298470076781154873344309766038206149860013091147233286644292166316040186935338249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P00AtanP4 * (q11EdgeS001G015082P00AtanDown ^ 2)) = q11EdgeS001G015082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P00AtanDown ^ 2) 4 q11EdgeS001G015082P00AtanP4 q11EdgeS001G015082P00AtanP5 q11EdgeS001G015082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0cdf643a5fd6b2f9 : q11EdgeS001G015082P00AtanP6 = N3.frac (229916888909761663031166510219678912731749404907817031359665492693598944880362993867494157711646127692187907126815561036001911601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G015082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P00AtanP6_exact : (q11EdgeS001G015082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G015082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G015082P00AtanP6 = N3.frac (229916888909761663031166510219678912731749404907817031359665492693598944880362993867494157711646127692187907126815561036001911601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0cdf643a5fd6b2f9
  have hBridge2 : q11EdgeS001G015082P00AtanP5 = N3.frac (92891447096128437029833367298470076781154873344309766038206149860013091147233286644292166316040186935338249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6dcf1fb1cb8276e2
  have hBridge3 : q11EdgeS001G015082P00AtanDown = N3.frac (49750514093) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49750514093 : Int) * (49750514093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2475113652517791612649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P00AtanDown ^ 2) = (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanDown) := pow_two q11EdgeS001G015082P00AtanDown
  have hBridge10 : (q11EdgeS001G015082P00AtanDown ^ 2) = N3.frac (2475113652517791612649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92891447096128437029833367298470076781154873344309766038206149860013091147233286644292166316040186935338249 : Int) * (2475113652517791612649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (229916888909761663031166510219678912731749404907817031359665492693598944880362993867494157711646127692187907126815561036001911601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P00AtanP5 * (q11EdgeS001G015082P00AtanDown ^ 2)) = N3.frac (229916888909761663031166510219678912731749404907817031359665492693598944880362993867494157711646127692187907126815561036001911601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (229916888909761663031166510219678912731749404907817031359665492693598944880362993867494157711646127692187907126815561036001911601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (229916888909761663031166510219678912731749404907817031359665492693598944880362993867494157711646127692187907126815561036001911601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P00AtanP5 * (q11EdgeS001G015082P00AtanDown ^ 2)) = q11EdgeS001G015082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P00AtanDown ^ 2) 5 q11EdgeS001G015082P00AtanP5 q11EdgeS001G015082P00AtanP6 q11EdgeS001G015082P00AtanP5_exact hBridge19
def q11EdgeS001G015082P00AtanSeries : QI := ⟨((998729593793796635244516559119015786866120451895623104205932060926965920956952928754277895580892224236369499092631433462688012600562314066585563360992397748461 : Rat) / (6435 * 2 ^ 520)), ((998729593813885098489898556832531256723974376337741964311838888719352034671358631452079097125191426116419331077176072683735583340539102248063419122624160995091 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G015082P00AtanShifted : QI := ⟨((998729593793796635244516559119015786866120451895623104205932060926965920956952928754277895580892224236369499092631433462688012600562314066585563360992397748461 : Rat) / (6435 * 2 ^ 520)), ((998729593813885098489898556832531256723974376337741964311838888719352034671358631452079097125191426116419331077176072683735583340539102248063419122624160995091 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G015082P00AtanPositive : QI := ⟨((642704258417196940283105211588990788396193773511207156790200697186865664367578415954297371516301920242064342709772969803011365658665430071693280122495684786486902051463937401 : Rat) / (122737884521484375 * 2 ^ 520)), ((642704258417580097314275473545603693014411723446115847690788329712947541875513732680933278260442716781725206780735604640624372730150706036146978390309886232142053126448169607 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G015082P00AtanValue : QI := ⟨((1677392222941 : Rat) / 1099511627776), ((1677392222943 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3a4f11f1f14ab52d : q11EdgeS001G015082P00AtanSeries.lo = N3.frac (998729593793796635244516559119015786866120451895623104205932060926965920956952928754277895580892224236369499092631433462688012600562314066585563360992397748461) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dab3f6005e7a14b6 : q11EdgeS001G015082P00AtanSeries.hi = N3.frac (998729593813885098489898556832531256723974376337741964311838888719352034671358631452079097125191426116419331077176072683735583340539102248063419122624160995091) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P00AtanSeries_exact : atser q11EdgeS001G015082P00AtanRatio = q11EdgeS001G015082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G015082P00AtanRatio q11EdgeS001G015082P00AtanDown q11EdgeS001G015082P00AtanUp q11EdgeS001G015082P00AtanH0 q11EdgeS001G015082P00AtanP6 q11EdgeS001G015082P00AtanSeries
    q11EdgeS001G015082P00AtanDown_exact q11EdgeS001G015082P00AtanUp_exact q11EdgeS001G015082P00AtanH0_exact q11EdgeS001G015082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P00AtanDown = N3.frac (49750514093) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G015082P00AtanUp = N3.frac (24875257047) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G015082P00AtanH0 = N3.frac (1277342435906803986137032595588121352085956550180822890974437853952874020861437333500722008692049082698367481091625504685419) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a35ac097b8dd859a
  have hBridge7 : q11EdgeS001G015082P00AtanP6 = N3.frac (229916888909761663031166510219678912731749404907817031359665492693598944880362993867494157711646127692187907126815561036001911601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0cdf643a5fd6b2f9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (49750514093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49750514093 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G015082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (49750514093 : Int) * (1277342435906803986137032595588121352085956550180822890974437853952874020861437333500722008692049082698367481091625504685419 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (63548442859168400946899016776007200950346596297156690935760772955835134732720514060564011319109056385832853836141825695130175491109967 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanH0) = N3.frac (63548442859168400946899016776007200950346596297156690935760772955835134732720514060564011319109056385832853836141825695130175491109967) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (49750514093 : Int) * (229916888909761663031166510219678912731749404907817031359665492693598944880362993867494157711646127692187907126815561036001911601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11438483421923813021903166564913764273795815897410714584524461046018682838160429325360440667828415305979072039516812707533314783480490692893 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanP6) = N3.frac (11438483421923813021903166564913764273795815897410714584524461046018682838160429325360440667828415305979072039516812707533314783480490692893) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11438483421923813021903166564913764273795815897410714584524461046018682838160429325360440667828415305979072039516812707533314783480490692893 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (11438483421923813021903166564913764273795815897410714584524461046018682838160429325360440667828415305979072039516812707533314783480490692893 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanP6) / (13 : Rat)) = N3.frac (11438483421923813021903166564913764273795815897410714584524461046018682838160429325360440667828415305979072039516812707533314783480490692893) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((63548442859168400946899016776007200950346596297156690935760772955835134732720514060564011319109056385832853836141825695130175491109967 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (11438483421923813021903166564913764273795815897410714584524461046018682838160429325360440667828415305979072039516812707533314783480490692893 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (998729593793796635244516559119015786866120451895623104205932060926965920956952928754277895580892224236369499092631433462688012600562314066585563360992397748461 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanH0) - ((q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanP6) / (13 : Rat))) = N3.frac (998729593793796635244516559119015786866120451895623104205932060926965920956952928754277895580892224236369499092631433462688012600562314066585563360992397748461) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((63548442859168400946899016776007200950346596297156690935760772955835134732720514060564011319109056385832853836141825695130175491109967 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (11438483421923813021903166564913764273795815897410714584524461046018682838160429325360440667828415305979072039516812707533314783480490692893 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (998729593793796646568615146823590678550255351160249735263789799363573359636169364312773905359717256343205760242762586381969331722206894524567199006678183712531 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanH0) + ((q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanP6) / (13 : Rat))) = N3.frac (998729593793796646568615146823590678550255351160249735263789799363573359636169364312773905359717256343205760242762586381969331722206894524567199006678183712531) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24875257047 : Int) * 1099511627776 - (49750514093 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G015082P00AtanUp - q11EdgeS001G015082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((998729593793796646568615146823590678550255351160249735263789799363573359636169364312773905359717256343205760242762586381969331722206894524567199006678183712531 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (998729593813885098489898556832531256723974376337741964311838888719352034671358631452079097125191426116419331077176072683735583340539102248063419122624160995091 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanH0) + ((q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G015082P00AtanUp - q11EdgeS001G015082P00AtanDown)) = N3.frac (998729593813885098489898556832531256723974376337741964311838888719352034671358631452079097125191426116419331077176072683735583340539102248063419122624160995091) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G015082P00AtanSeries.lo = N3.frac (998729593793796635244516559119015786866120451895623104205932060926965920956952928754277895580892224236369499092631433462688012600562314066585563360992397748461) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a4f11f1f14ab52d
  have hBridge52 : q11EdgeS001G015082P00AtanSeries.hi = N3.frac (998729593813885098489898556832531256723974376337741964311838888719352034671358631452079097125191426116419331077176072683735583340539102248063419122624160995091) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dab3f6005e7a14b6
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (998729593793796635244516559119015786866120451895623104205932060926965920956952928754277895580892224236369499092631433462688012600562314066585563360992397748461 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (998729593793796635244516559119015786866120451895623104205932060926965920956952928754277895580892224236369499092631433462688012600562314066585563360992397748461 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanH0) - ((q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanP6) / (13 : Rat))) = q11EdgeS001G015082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (998729593813885098489898556832531256723974376337741964311838888719352034671358631452079097125191426116419331077176072683735583340539102248063419122624160995091 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (998729593813885098489898556832531256723974376337741964311838888719352034671358631452079097125191426116419331077176072683735583340539102248063419122624160995091 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanH0) + ((q11EdgeS001G015082P00AtanDown * q11EdgeS001G015082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G015082P00AtanUp - q11EdgeS001G015082P00AtanDown)) = q11EdgeS001G015082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_575fc85a1a324647 : q11EdgeS001G015082P00AtanShifted.lo = N3.frac (998729593793796635244516559119015786866120451895623104205932060926965920956952928754277895580892224236369499092631433462688012600562314066585563360992397748461) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c0171e04a508fa8a : q11EdgeS001G015082P00AtanShifted.hi = N3.frac (998729593813885098489898556832531256723974376337741964311838888719352034671358631452079097125191426116419331077176072683735583340539102248063419122624160995091) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P00AtanShifted_exact : atanS q11EdgeS001G015082P00AtanReduced = q11EdgeS001G015082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G015082P00AtanReduced q11EdgeS001G015082P00AtanRatio q11EdgeS001G015082P00AtanIndex q11EdgeS001G015082P00AtanSeries q11EdgeS001G015082P00AtanShifted
    q11EdgeS001G015082P00AtanIndex_exact q11EdgeS001G015082P00AtanRatio_exact q11EdgeS001G015082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P00AtanSeries.lo = N3.frac (998729593793796635244516559119015786866120451895623104205932060926965920956952928754277895580892224236369499092631433462688012600562314066585563360992397748461) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a4f11f1f14ab52d
  have hBridge5 : q11EdgeS001G015082P00AtanSeries.hi = N3.frac (998729593813885098489898556832531256723974376337741964311838888719352034671358631452079097125191426116419331077176072683735583340539102248063419122624160995091) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dab3f6005e7a14b6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (998729593793796635244516559119015786866120451895623104205932060926965920956952928754277895580892224236369499092631433462688012600562314066585563360992397748461 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (998729593793796635244516559119015786866120451895623104205932060926965920956952928754277895580892224236369499092631433462688012600562314066585563360992397748461 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G015082P00AtanSeries.lo) = N3.frac (998729593793796635244516559119015786866120451895623104205932060926965920956952928754277895580892224236369499092631433462688012600562314066585563360992397748461) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (998729593813885098489898556832531256723974376337741964311838888719352034671358631452079097125191426116419331077176072683735583340539102248063419122624160995091 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (998729593813885098489898556832531256723974376337741964311838888719352034671358631452079097125191426116419331077176072683735583340539102248063419122624160995091 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G015082P00AtanSeries.hi) = N3.frac (998729593813885098489898556832531256723974376337741964311838888719352034671358631452079097125191426116419331077176072683735583340539102248063419122624160995091) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G015082P00AtanShifted.lo = N3.frac (998729593793796635244516559119015786866120451895623104205932060926965920956952928754277895580892224236369499092631433462688012600562314066585563360992397748461) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_575fc85a1a324647
  have hBridge17 : q11EdgeS001G015082P00AtanShifted.hi = N3.frac (998729593813885098489898556832531256723974376337741964311838888719352034671358631452079097125191426116419331077176072683735583340539102248063419122624160995091) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0171e04a508fa8a
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (998729593793796635244516559119015786866120451895623104205932060926965920956952928754277895580892224236369499092631433462688012600562314066585563360992397748461 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (998729593793796635244516559119015786866120451895623104205932060926965920956952928754277895580892224236369499092631433462688012600562314066585563360992397748461 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G015082P00AtanSeries.lo) = q11EdgeS001G015082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (998729593813885098489898556832531256723974376337741964311838888719352034671358631452079097125191426116419331077176072683735583340539102248063419122624160995091 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (998729593813885098489898556832531256723974376337741964311838888719352034671358631452079097125191426116419331077176072683735583340539102248063419122624160995091 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G015082P00AtanSeries.hi) = q11EdgeS001G015082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G015082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_908fcbafd0025f0e : q11EdgeS001G015082P00AtanPositive.lo = N3.frac (642704258417196940283105211588990788396193773511207156790200697186865664367578415954297371516301920242064342709772969803011365658665430071693280122495684786486902051463937401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_746dac51cfeb863c : q11EdgeS001G015082P00AtanPositive.hi = N3.frac (642704258417580097314275473545603693014411723446115847690788329712947541875513732680933278260442716781725206780735604640624372730150706036146978390309886232142053126448169607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P00AtanPositive_exact : atanP q11EdgeS001G015082P00AtanMagnitude = q11EdgeS001G015082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G015082P00AtanMagnitude q11EdgeS001G015082P00AtanReduced q11EdgeS001G015082P00AtanShifted q11EdgeS001G015082P00AtanPositive
    q11EdgeS001G015082P00AtanReduced_exact q11EdgeS001G015082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P00AtanMagnitude = N3.frac (1197596637747635583799) (54188647850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54188647850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54188647849999999999 rfl
  have hInt7 : (1 : Int) * 54188647850000000000 < (1197596637747635583799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1143407989897635583798 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G015082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G015082P00AtanShifted.lo = N3.frac (998729593793796635244516559119015786866120451895623104205932060926965920956952928754277895580892224236369499092631433462688012600562314066585563360992397748461) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_575fc85a1a324647
  have hBridge24 : q11EdgeS001G015082P00AtanShifted.hi = N3.frac (998729593813885098489898556832531256723974376337741964311838888719352034671358631452079097125191426116419331077176072683735583340539102248063419122624160995091) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0171e04a508fa8a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (998729593813885098489898556832531256723974376337741964311838888719352034671358631452079097125191426116419331077176072683735583340539102248063419122624160995091 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (642704258417196940283105211588990788396193773511207156790200697186865664367578415954297371516301920242064342709772969803011365658665430071693280122495684786486902051463937401 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082P00AtanShifted.hi) = N3.frac (642704258417196940283105211588990788396193773511207156790200697186865664367578415954297371516301920242064342709772969803011365658665430071693280122495684786486902051463937401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (998729593793796635244516559119015786866120451895623104205932060926965920956952928754277895580892224236369499092631433462688012600562314066585563360992397748461 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (642704258417580097314275473545603693014411723446115847690788329712947541875513732680933278260442716781725206780735604640624372730150706036146978390309886232142053126448169607 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082P00AtanShifted.lo) = N3.frac (642704258417580097314275473545603693014411723446115847690788329712947541875513732680933278260442716781725206780735604640624372730150706036146978390309886232142053126448169607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G015082P00AtanPositive.lo = N3.frac (642704258417196940283105211588990788396193773511207156790200697186865664367578415954297371516301920242064342709772969803011365658665430071693280122495684786486902051463937401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_908fcbafd0025f0e
  have hBridge46 : q11EdgeS001G015082P00AtanPositive.hi = N3.frac (642704258417580097314275473545603693014411723446115847690788329712947541875513732680933278260442716781725206780735604640624372730150706036146978390309886232142053126448169607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_746dac51cfeb863c
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (642704258417196940283105211588990788396193773511207156790200697186865664367578415954297371516301920242064342709772969803011365658665430071693280122495684786486902051463937401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (642704258417196940283105211588990788396193773511207156790200697186865664367578415954297371516301920242064342709772969803011365658665430071693280122495684786486902051463937401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082P00AtanShifted.hi) = q11EdgeS001G015082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (642704258417580097314275473545603693014411723446115847690788329712947541875513732680933278260442716781725206780735604640624372730150706036146978390309886232142053126448169607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (642704258417580097314275473545603693014411723446115847690788329712947541875513732680933278260442716781725206780735604640624372730150706036146978390309886232142053126448169607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082P00AtanShifted.lo) = q11EdgeS001G015082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G015082P00AtanValue_exact : atanI q11EdgeS001G015082P00AtanArgument = q11EdgeS001G015082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G015082P00AtanArgument q11EdgeS001G015082P00AtanMagnitude q11EdgeS001G015082P00AtanPositive q11EdgeS001G015082P00AtanValue
    q11EdgeS001G015082P00AtanMagnitude_exact q11EdgeS001G015082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P00AtanArgument = N3.frac (1197596637747635583799) (54188647850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (54188647850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54188647849999999999 rfl
  have hInt7 : (0 : Int) * 54188647850000000000 ≤ (1197596637747635583799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1197596637747635583799 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G015082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082P00AtanPositive.lo = N3.frac (642704258417196940283105211588990788396193773511207156790200697186865664367578415954297371516301920242064342709772969803011365658665430071693280122495684786486902051463937401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_908fcbafd0025f0e
  have hBridge10 : q11EdgeS001G015082P00AtanPositive.hi = N3.frac (642704258417580097314275473545603693014411723446115847690788329712947541875513732680933278260442716781725206780735604640624372730150706036146978390309886232142053126448169607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_746dac51cfeb863c
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1677392222941 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (642704258417196940283105211588990788396193773511207156790200697186865664367578415954297371516301920242064342709772969803011365658665430071693280122495684786486902051463937401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 389094638161523589293823262439546814551734105234283616344868672631225181508155441345959232052993749529115074195025664693645888876792771013181698469883863908587535535676850176 rfl
  have hInt13 : (642704258417196940283105211588990788396193773511207156790200697186865664367578415954297371516301920242064342709772969803011365658665430071693280122495684786486902051463937401 : Int) * 1099511627776 < ((1677392222941 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32190733074709869376874251542165196338547726091458822061630926442747238089126173867517628829350115496204042052191316445240372040662679072781683030868827291412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G015082P00AtanPositive.lo) = N3.frac (1677392222941) 1099511627776 := root129_rdn_cert (1677392222941 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1677392222943 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (642704258417580097314275473545603693014411723446115847690788329712947541875513732680933278260442716781725206780735604640624372730150706036146978390309886232142053126448169607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 389094877961124424742907192762080760934580251942888411624776987761455212932439666872465925022394682170596563525571519073734197652391417954762538010998733923696921888300204031 rfl
  have hInt17 : (642704258417580097314275473545603693014411723446115847690788329712947541875513732680933278260442716781725206780735604640624372730150706036146978390309886232142053126448169607 : Int) * 1099511627776 ≤ (1677392222943 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32190493275109033927790321219631249955701579382854026781722611312517206664841948341010935859949182854722552721645462065152063265064032131200843489753957276303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G015082P00AtanPositive.hi) = N3.frac (1677392222943) 1099511627776 := root129_rup_cert (1677392222943 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G015082P00AtanValue.lo = N3.frac (1677392222941) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G015082P00AtanValue.hi = N3.frac (1677392222943) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1677392222941 : Int) * 1099511627776 = (1677392222941 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G015082P00AtanPositive.lo) = q11EdgeS001G015082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1677392222943 : Int) * 1099511627776 = (1677392222943 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G015082P00AtanPositive.hi) = q11EdgeS001G015082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G015082P00 : EV := ⟨⟨((-387196386883 : Rat) / 1099511627776), ((-387196386879 : Rat) / 1099511627776)⟩, ⟨((843670081023 : Rat) / 1099511627776), ((1647793127 : Rat) / 2147483648)⟩, ⟨((1677392222941 : Rat) / 1099511627776), ((1677392222943 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G015082P00AtU_exact : edge q11EdgeS001G015082P00U q11EdgeS001G015082Y = q11EdgeS001G015082P00 := by
  refine q11Edge082_exact q11EdgeS001G015082P00U q11EdgeS001G015082Y q11EdgeS001G015082P00LogArgument q11EdgeS001G015082P00AtanArgument q11EdgeS001G015082P00LogValue q11EdgeS001G015082P00AtanValue q11EdgeS001G015082P00
    q11EdgeS001G015082P00LogArgument_exact q11EdgeS001G015082P00AtanArgument_exact q11EdgeS001G015082P00LogValue_exact q11EdgeS001G015082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P00U = N3.frac (10778369739728720254191) (5009071115120639045000) := rfl
  have hBridge5 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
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
  have hInt17 : 0 < (5009071115120639045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5009071115120639044999 rfl
  have hInt18 : (0 : Int) * 5009071115120639045000 ≤ (10778369739728720254191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10778369739728720254191 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G015082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001814223024127809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001814223024127808 rfl
  have hInt22 : (0 : Int) * 1001814223024127809 ≤ (97539566130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97539566130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G015082P00LogValue.lo = N3.frac (843670081023) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G015082P00LogValue.hi = N3.frac (1647793127) (1073741824) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (843670081023 : Int) * (1099511627776 : Int) = (843670081023 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P00LogValue.lo) = N3.frac (843670081023) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1647793127 : Int) * (2147483648 : Int) = (1647793127 : Int) * 2 * 1073741824 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P00LogValue.hi) = N3.frac (1647793127) (2147483648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G015082P00AtanValue.lo = N3.frac (1677392222941) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G015082P00AtanValue.hi = N3.frac (1677392222943) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((843670081023 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-255841546753 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P00LogValue.lo) - (1 : Rat)) = N3.frac (-255841546753) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5507531935432037322981292113920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10778369739728720254191 : Int) * (-255841546753 : Int) * (5507531935432037322981292113920000 : Int) = (-2757554785687925824449464770691823 : Int) * 5009071115120639045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P00LogValue.lo) - (1 : Rat))) = N3.frac (-2757554785687925824449464770691823) (5507531935432037322981292113920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (97539566130000000 : Int) * (1677392222941 : Int) * (8605518649112558317158268928 : Int) = (1278219606683604473346328125 : Int) * 1001814223024127809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G015082Y * q11EdgeS001G015082P00AtanValue.lo) = N3.frac (1278219606683604473346328125) (8605518649112558317158268928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5507531935432037322981292113920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5507531935432037322981292113920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2757554785687925824449464770691823 : Int) * 8605518649112558317158268928 + (1278219606683604473346328125 : Int) * 5507531935432037322981292113920000) * (5507531935432037322981292113920000 : Int) = (-1939494237410418961507814770691823 : Int) * 5507531935432037322981292113920000 * 8605518649112558317158268928 := rfl
  have hBridge57 : ((q11EdgeS001G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P00AtanValue.lo)) = N3.frac (-1939494237410418961507814770691823) (5507531935432037322981292113920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1647793127 : Int) * 1 - (1 : Int) * 2147483648) * (2147483648 : Int) = (-499690521 : Int) * 2147483648 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P00LogValue.hi) - (1 : Rat)) = N3.frac (-499690521) (2147483648) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10756898311390697896447836160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10778369739728720254191 : Int) * (-499690521 : Int) * (10756898311390697896447836160000 : Int) = (-5385849190775678622479953223511 : Int) * 5009071115120639045000 * 2147483648 := rfl
  have hBridge67 : (q11EdgeS001G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5385849190775678622479953223511) (10756898311390697896447836160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (97539566130000000 : Int) * (1677392222943 : Int) * (8605518649112558317158268928 : Int) = (1278219606685128529067109375 : Int) * 1001814223024127809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G015082Y * q11EdgeS001G015082P00AtanValue.hi) = N3.frac (1278219606685128529067109375) (8605518649112558317158268928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10756898311390697896447836160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8605518649112558317158268928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10756898311390697896447836160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5385849190775678622479953223511 : Int) * 8605518649112558317158268928 + (1278219606685128529067109375 : Int) * 10756898311390697896447836160000) * (10756898311390697896447836160000 : Int) = (-3788074682419267961146066504761 : Int) * 10756898311390697896447836160000 * 8605518649112558317158268928 := rfl
  have hBridge77 : ((q11EdgeS001G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P00AtanValue.hi)) = N3.frac (-3788074682419267961146066504761) (10756898311390697896447836160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5507531935432037322981292113920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-387196386883 : Int) * 5507531935432037322981292113920000 ≤ (-1939494237410418961507814770691823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4719351712367102444542745328484352 rfl
  have hInt80 : (-1939494237410418961507814770691823 : Int) * 1099511627776 < ((-387196386883 : Int)+1) * 5507531935432037322981292113920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 788180223064934878438546785435647 rfl
  have hBridge81 : (rdn ((q11EdgeS001G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P00AtanValue.lo))) = N3.frac (-387196386883) 1099511627776 := root129_rdn_cert (-387196386883 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10756898311390697896447836160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-387196386879 : Int)-1) * 10756898311390697896447836160000 < (-3788074682419267961146066504761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2187807880182242396895616958463 rfl
  have hInt84 : (-3788074682419267961146066504761 : Int) * 1099511627776 ≤ (-387196386879 : Int) * 10756898311390697896447836160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8569090431208455499552219201536 rfl
  have hBridge85 : (rup ((q11EdgeS001G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P00AtanValue.hi))) = N3.frac (-387196386879) 1099511627776 := root129_rup_cert (-387196386879 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G015082P00.g.lo = N3.frac (-387196386883) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-387196386883 : Int) * 1099511627776 = (-387196386883 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P00AtanValue.lo))) = q11EdgeS001G015082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G015082P00.g.hi = N3.frac (-387196386879) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-387196386879 : Int) * 1099511627776 = (-387196386879 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P00AtanValue.hi))) = q11EdgeS001G015082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G015082P00.l.lo = N3.frac (843670081023) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (843670081023 : Int) * 1099511627776 = (843670081023 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P00LogValue.lo) = q11EdgeS001G015082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G015082P00.l.hi = N3.frac (1647793127) (2147483648) := rfl
  have hInt102 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1647793127 : Int) * 2147483648 = (1647793127 : Int) * 2147483648 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P00LogValue.hi) = q11EdgeS001G015082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G015082P00.a.lo = N3.frac (1677392222941) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1677392222941 : Int) * 1099511627776 = (1677392222941 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G015082P00AtanValue.lo = q11EdgeS001G015082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G015082P00.a.hi = N3.frac (1677392222943) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1677392222943 : Int) * 1099511627776 = (1677392222943 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G015082P00AtanValue.hi = q11EdgeS001G015082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G015082P00_exact : edge (q11EdgeS001G015082X - pinnedEdge 0) q11EdgeS001G015082Y = q11EdgeS001G015082P00 := by
  rw [q11EdgeS001G015082P00U_exact]
  exact q11EdgeS001G015082P00AtU_exact

end Li2Lean.P0.Q11Data
end
