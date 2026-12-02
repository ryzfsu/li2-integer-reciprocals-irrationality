/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G013.Coordinates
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
def q11EdgeS001G013082P05U : Rat := ((59752806288689821117 : Rat) / 39128346870181602500)
def q11EdgeS001G013082P05LogArgument : Rat := ((3583886436401789118093562045565459127689 : Rat) / 1531027528793250408124951329468006250000)
def q11EdgeS001G013082P05AtanArgument : Rat := ((59752806288689821117 : Rat) / 3672679815625000000)
theorem q11EdgeS001G013082P05U_exact : q11EdgeS001G013082X - pinnedEdge 5 = q11EdgeS001G013082P05U := by
  have hBridge1 : q11EdgeS001G013082X = N3.frac (187980219600197446609) (78256693740363205000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39128346870181602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187980219600197446609 : Int) * 32 - (28 : Int) * 78256693740363205000) * (39128346870181602500 : Int) = (59752806288689821117 : Int) * 78256693740363205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G013082X - pinnedEdge 5) = N3.frac (59752806288689821117) (39128346870181602500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G013082P05U = N3.frac (59752806288689821117) (39128346870181602500) := rfl
  have hInt9 : (39128346870181602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39128346870181602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (59752806288689821117 : Int) * 39128346870181602500 = (59752806288689821117 : Int) * 39128346870181602500 := rfl
  have hBridge12 : (q11EdgeS001G013082X - pinnedEdge 5) = q11EdgeS001G013082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G013082P05LogArgument_exact : q11EdgeS001G013082P05U ^ 2 + q11EdgeS001G013082Y ^ 2 = q11EdgeS001G013082P05LogArgument := by
  have hBridge1 : q11EdgeS001G013082P05U = N3.frac (59752806288689821117) (39128346870181602500) := rfl
  have hInt2 : (39128346870181602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39128346870181602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531027528793250408124951329468006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59752806288689821117 : Int) * (59752806288689821117 : Int) * (1531027528793250408124951329468006250000 : Int) = (3570397859373689834099421420565459127689 : Int) * 39128346870181602500 * 39128346870181602500 := rfl
  have hBridge6 : (q11EdgeS001G013082P05U * q11EdgeS001G013082P05U) = N3.frac (3570397859373689834099421420565459127689) (1531027528793250408124951329468006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P05U ^ 2) = (q11EdgeS001G013082P05U * q11EdgeS001G013082P05U) := pow_two q11EdgeS001G013082P05U
  have hBridge8 : (q11EdgeS001G013082P05U ^ 2) = N3.frac (3570397859373689834099421420565459127689) (1531027528793250408124951329468006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt10 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (244964404606920065299992212714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1469071926250000 : Int) * (1469071926250000 : Int) * (244964404606920065299992212714881 : Int) = (2158172324495885439062500000000 : Int) * 15651338748072641 * 15651338748072641 := rfl
  have hBridge14 : (q11EdgeS001G013082Y * q11EdgeS001G013082Y) = N3.frac (2158172324495885439062500000000) (244964404606920065299992212714881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G013082Y ^ 2) = (q11EdgeS001G013082Y * q11EdgeS001G013082Y) := pow_two q11EdgeS001G013082Y
  have hBridge16 : (q11EdgeS001G013082Y ^ 2) = N3.frac (2158172324495885439062500000000) (244964404606920065299992212714881) := hBridge15.trans hBridge14
  have hInt17 : (1531027528793250408124951329468006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244964404606920065299992212714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1531027528793250408124951329468006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3570397859373689834099421420565459127689 : Int) * 244964404606920065299992212714881 + (2158172324495885439062500000000 : Int) * 1531027528793250408124951329468006250000) * (1531027528793250408124951329468006250000 : Int) = (3583886436401789118093562045565459127689 : Int) * 1531027528793250408124951329468006250000 * 244964404606920065299992212714881 := rfl
  have hBridge21 : ((q11EdgeS001G013082P05U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = N3.frac (3583886436401789118093562045565459127689) (1531027528793250408124951329468006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G013082P05LogArgument = N3.frac (3583886436401789118093562045565459127689) (1531027528793250408124951329468006250000) := rfl
  have hInt23 : (1531027528793250408124951329468006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1531027528793250408124951329468006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3583886436401789118093562045565459127689 : Int) * 1531027528793250408124951329468006250000 = (3583886436401789118093562045565459127689 : Int) * 1531027528793250408124951329468006250000 := rfl
  have hBridge26 : ((q11EdgeS001G013082P05U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = q11EdgeS001G013082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G013082P05AtanArgument_exact : q11EdgeS001G013082P05U / q11EdgeS001G013082Y = q11EdgeS001G013082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G013082P05U = N3.frac (59752806288689821117) (39128346870181602500) := rfl
  have hBridge2 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt3 : (39128346870181602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3672679815625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1469071926250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59752806288689821117 : Int) * 15651338748072641 * (3672679815625000000 : Int) = (59752806288689821117 : Int) * 39128346870181602500 * (1469071926250000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G013082P05U / q11EdgeS001G013082Y) = N3.frac (59752806288689821117) (3672679815625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G013082P05AtanArgument = N3.frac (59752806288689821117) (3672679815625000000) := rfl
  have hInt10 : (3672679815625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3672679815625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (59752806288689821117 : Int) * 3672679815625000000 = (59752806288689821117 : Int) * 3672679815625000000 := rfl
  have hBridge13 : (q11EdgeS001G013082P05U / q11EdgeS001G013082Y) = q11EdgeS001G013082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G013082P05LogK : Int := 1
def q11EdgeS001G013082P05LogDown : Rat := ((1286888947241 : Rat) / 1099511627776)
def q11EdgeS001G013082P05LogUp : Rat := ((643444473621 : Rat) / 549755813888)
def q11EdgeS001G013082P05LogY : Rat := ((187377319465 : Rat) / 2386400575017)
theorem q11EdgeS001G013082P05LogK_exact : logRed q11EdgeS001G013082P05LogArgument = q11EdgeS001G013082P05LogK := by
  have hBridge1 : q11EdgeS001G013082P05LogArgument = N3.frac (3583886436401789118093562045565459127689) (1531027528793250408124951329468006250000) := rfl
  have hInt2 : (1531027528793250408124951329468006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (214589282391924018817934036564870667209 : Int) * 3583886436401789118093562045565459127689 + (-502318608972225693340249445423830798809 : Int) * 1531027528793250408124951329468006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G013082P05LogArgument.num = (3583886436401789118093562045565459127689 : Int) ∧ q11EdgeS001G013082P05LogArgument.den = (1531027528793250408124951329468006250000 : Nat) := N3.canonical hInt2 (214589282391924018817934036564870667209) (-502318608972225693340249445423830798809) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3583886436401789118093562045565459127689 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3583886436401789118093562045565459127689 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3583886436401789118093562045565459127689 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1531027528793250408124951329468006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1531027528793250408124951329468006250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1531027528793250408124951329468006250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1531027528793250408124951329468006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3062055057586500816249902658936012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3583886436401789118093562045565459127689 : Int) * 1 * (3062055057586500816249902658936012500000 : Int) = (3583886436401789118093562045565459127689 : Int) * 1531027528793250408124951329468006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G013082P05LogArgument / pow2z (1 : Int)) = N3.frac (3583886436401789118093562045565459127689) (3062055057586500816249902658936012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3062055057586500816249902658936012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3062055057586500816249902658936012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3583886436401789118093562045565459127689 : Int) * 3 ≤ (4 : Int) * 3062055057586500816249902658936012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1496560921140635910718924499047672616933 rfl
  have hBridge42 : (q11EdgeS001G013082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3062055057586500816249902658936012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3062055057586500816249902658936012499999 rfl
  have hInt45 : (2 : Int) * 3062055057586500816249902658936012500000 ≤ (3583886436401789118093562045565459127689 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4627549194032365721780880818824352383067 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G013082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G013082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G013082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3583886436401789118093562045565459127689 : Int) - (Nat.log2 1531027528793250408124951329468006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G013082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G013082P05LogDown_exact : rdn (q11EdgeS001G013082P05LogArgument / pow2z q11EdgeS001G013082P05LogK) = q11EdgeS001G013082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G013082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G013082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P05LogArgument = N3.frac (3583886436401789118093562045565459127689) (1531027528793250408124951329468006250000) := rfl
  have hInt10 : (1531027528793250408124951329468006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3062055057586500816249902658936012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3583886436401789118093562045565459127689 : Int) * 1 * (3062055057586500816249902658936012500000 : Int) = (3583886436401789118093562045565459127689 : Int) * 1531027528793250408124951329468006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P05LogArgument / pow2z q11EdgeS001G013082P05LogK) = N3.frac (3583886436401789118093562045565459127689) (3062055057586500816249902658936012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3062055057586500816249902658936012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1286888947241 : Int) * 3062055057586500816249902658936012500000 ≤ (3583886436401789118093562045565459127689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 987387876911480258838440538712910589664 rfl
  have hInt18 : (3583886436401789118093562045565459127689 : Int) * 1099511627776 < ((1286888947241 : Int)+1) * 3062055057586500816249902658936012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2074667180675020557411462120223101910335 rfl
  have hBridge19 : (rdn (q11EdgeS001G013082P05LogArgument / pow2z q11EdgeS001G013082P05LogK)) = N3.frac (1286888947241) 1099511627776 := root129_rdn_cert (1286888947241 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082P05LogDown = N3.frac (1286888947241) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1286888947241 : Int) * 1099511627776 = (1286888947241 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G013082P05LogArgument / pow2z q11EdgeS001G013082P05LogK)) = q11EdgeS001G013082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082P05LogUp_exact : rup (q11EdgeS001G013082P05LogArgument / pow2z q11EdgeS001G013082P05LogK) = q11EdgeS001G013082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G013082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G013082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P05LogArgument = N3.frac (3583886436401789118093562045565459127689) (1531027528793250408124951329468006250000) := rfl
  have hInt10 : (1531027528793250408124951329468006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3062055057586500816249902658936012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3583886436401789118093562045565459127689 : Int) * 1 * (3062055057586500816249902658936012500000 : Int) = (3583886436401789118093562045565459127689 : Int) * 1531027528793250408124951329468006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P05LogArgument / pow2z q11EdgeS001G013082P05LogK) = N3.frac (3583886436401789118093562045565459127689) (3062055057586500816249902658936012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3062055057586500816249902658936012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1286888947242 : Int)-1) * 3062055057586500816249902658936012500000 < (3583886436401789118093562045565459127689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 987387876911480258838440538712910589663 rfl
  have hInt18 : (3583886436401789118093562045565459127689 : Int) * 1099511627776 ≤ (1286888947242 : Int) * 3062055057586500816249902658936012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2074667180675020557411462120223101910336 rfl
  have hBridge19 : (rup (q11EdgeS001G013082P05LogArgument / pow2z q11EdgeS001G013082P05LogK)) = N3.frac (1286888947242) 1099511627776 := root129_rup_cert (1286888947242 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082P05LogUp = N3.frac (643444473621) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1286888947242 : Int) * 549755813888 = (643444473621 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G013082P05LogArgument / pow2z q11EdgeS001G013082P05LogK)) = q11EdgeS001G013082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082P05LogY_exact : logCoordinate q11EdgeS001G013082P05LogDown = q11EdgeS001G013082P05LogY := by
  have hBridge1 : q11EdgeS001G013082P05LogDown = N3.frac (1286888947241) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1286888947241 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (187377319465 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G013082P05LogDown - (1 : Rat)) = N3.frac (187377319465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1286888947241 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2386400575017 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G013082P05LogDown + (1 : Rat)) = N3.frac (2386400575017) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (187377319465 : Int) * 1099511627776 * (2386400575017 : Int) = (187377319465 : Int) * 1099511627776 * (2386400575017 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G013082P05LogDown - (1 : Rat)) / (q11EdgeS001G013082P05LogDown + (1 : Rat))) = N3.frac (187377319465) (2386400575017) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G013082P05LogDown = ((q11EdgeS001G013082P05LogDown - (1 : Rat)) / (q11EdgeS001G013082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G013082P05LogDown = N3.frac (187377319465) (2386400575017) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G013082P05LogY = N3.frac (187377319465) (2386400575017) := rfl
  have hInt23 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (187377319465 : Int) * 2386400575017 = (187377319465 : Int) * 2386400575017 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G013082P05LogDown = q11EdgeS001G013082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G013082P05LogH0 : Rat := ((22008973037810171581187354530617114532390990329948015474090863285703255139787646388074752058422032318946160397570489067684588 : Rat) / 21963668510250676132622005901134969381343979132993801144440225789083471798223655631171906085830924223368327453314837247718313)
def q11EdgeS001G013082P05LogH1 : Rat := ((1290350107153624668211842934141945935223761037219283359832969333162717392158136204626747970474890899 : Rat) / 3856720714388606079000315868267631367556141832125177149451460067432179503259558927476505719895710617)
def q11EdgeS001G013082P05LogH2 : Rat := ((680219359124327481095820223857057247348784074044766904738606772423801980128 : Rat) / 3386113449547868007832696997460984858546759113302190175897528096822939438765)
def q11EdgeS001G013082P05LogH3 : Rat := ((119490340390309998037923993929468570311994143280477 : Rat) / 832420659894074364706323189279313461515928149577039)
def q11EdgeS001G013082P05LogH4 : Rat := ((2331851003240931433371452 : Rat) / 20881328249618716896684393)
def q11EdgeS001G013082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082P05LogP1 : Rat := ((35110259849888667886225 : Rat) / 5694907704441468244550289)
def q11EdgeS001G013082P05LogP2 : Rat := ((1232730346726704223611432365972057609544750625 : Rat) / 32431973762106793430116487893999225773347849983521)
def q11EdgeS001G013082P05LogP3 : Rat := ((43281482798417939749874223166525359480726916090943215547463497640625 : Rat) / 184697097248065527699965290770599174102550497089210373230774259826705787569)
def q11EdgeS001G013082P05LogP4 : Rat := ((1519624107740940414552463808735361100927467748749031465524061642231811111374264493437890625 : Rat) / 1051832922105983476090995236800263100242584136034139222577670927481503500888970616584501559971557441)
def q11EdgeS001G013082P05LogP5 : Rat := ((53354397296939631474245478545960777570684773600118841092949750401135842235714651627657130868438536270041494140625 : Rat) / 5990091411886548036169637973036809831275630672634673039392788851568219581333724263046883477953888424554998396358591976650449)
def q11EdgeS001G013082P05LogP6 : Rat := ((1873286753229748012993737898925685799815035916683405556335215192406439729082529261622250277532888359564271565882985467656614941650390625 : Rat) / 34113017731861374725449858445243367778062562959165543467842492200269505088040097829755857645369968875427405437090179925142419231937231942080554929761)
theorem q11EdgeS001G013082P05LogH6_exact : hsum (q11EdgeS001G013082P05LogY ^ 2) 6 0 = q11EdgeS001G013082P05LogH6 := by
  have hBridge1 : q11EdgeS001G013082P05LogY = N3.frac (187377319465) (2386400575017) := rfl
  have hInt2 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187377319465 : Int) * (187377319465 : Int) * (5694907704441468244550289 : Int) = (35110259849888667886225 : Int) * 2386400575017 * 2386400575017 := rfl
  have hBridge6 : (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) = N3.frac (35110259849888667886225) (5694907704441468244550289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P05LogY ^ 2) = (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) := pow_two q11EdgeS001G013082P05LogY
  have hBridge8 : (q11EdgeS001G013082P05LogY ^ 2) = N3.frac (35110259849888667886225) (5694907704441468244550289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G013082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G013082P05LogH5_exact : hsum (q11EdgeS001G013082P05LogY ^ 2) 5 1 = q11EdgeS001G013082P05LogH5 := by
  have hBridge1 : q11EdgeS001G013082P05LogY = N3.frac (187377319465) (2386400575017) := rfl
  have hInt2 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187377319465 : Int) * (187377319465 : Int) * (5694907704441468244550289 : Int) = (35110259849888667886225 : Int) * 2386400575017 * 2386400575017 := rfl
  have hBridge6 : (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) = N3.frac (35110259849888667886225) (5694907704441468244550289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P05LogY ^ 2) = (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) := pow_two q11EdgeS001G013082P05LogY
  have hBridge8 : (q11EdgeS001G013082P05LogY ^ 2) = N3.frac (35110259849888667886225) (5694907704441468244550289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35110259849888667886225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5694907704441468244550289 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G013082P05LogY ^ 2) * q11EdgeS001G013082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082P05LogY ^ 2) * q11EdgeS001G013082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082P05LogY ^ 2) * q11EdgeS001G013082P05LogH6)) = q11EdgeS001G013082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P05LogY ^ 2) 5 0 q11EdgeS001G013082P05LogH6 q11EdgeS001G013082P05LogH5 q11EdgeS001G013082P05LogH6_exact hBridge32
theorem q11EdgeS001G013082P05LogH4_exact : hsum (q11EdgeS001G013082P05LogY ^ 2) 4 2 = q11EdgeS001G013082P05LogH4 := by
  have hBridge1 : q11EdgeS001G013082P05LogY = N3.frac (187377319465) (2386400575017) := rfl
  have hInt2 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187377319465 : Int) * (187377319465 : Int) * (5694907704441468244550289 : Int) = (35110259849888667886225 : Int) * 2386400575017 * 2386400575017 := rfl
  have hBridge6 : (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) = N3.frac (35110259849888667886225) (5694907704441468244550289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P05LogY ^ 2) = (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) := pow_two q11EdgeS001G013082P05LogY
  have hBridge8 : (q11EdgeS001G013082P05LogY ^ 2) = N3.frac (35110259849888667886225) (5694907704441468244550289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P05LogH4 = N3.frac (2331851003240931433371452) (20881328249618716896684393) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62643984748856150690053179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35110259849888667886225 : Int) * (1 : Int) * (62643984748856150690053179 : Int) = (35110259849888667886225 : Int) * 5694907704441468244550289 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G013082P05LogY ^ 2) * q11EdgeS001G013082P05LogH5) = N3.frac (35110259849888667886225) (62643984748856150690053179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62643984748856150690053179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20881328249618716896684393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62643984748856150690053179 + (35110259849888667886225 : Int) * 9) * (20881328249618716896684393 : Int) = (2331851003240931433371452 : Int) * 9 * 62643984748856150690053179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082P05LogY ^ 2) * q11EdgeS001G013082P05LogH5)) = N3.frac (2331851003240931433371452) (20881328249618716896684393) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20881328249618716896684393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20881328249618716896684393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2331851003240931433371452 : Int) * 20881328249618716896684393 = (2331851003240931433371452 : Int) * 20881328249618716896684393 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082P05LogY ^ 2) * q11EdgeS001G013082P05LogH5)) = q11EdgeS001G013082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P05LogY ^ 2) 4 1 q11EdgeS001G013082P05LogH5 q11EdgeS001G013082P05LogH4 q11EdgeS001G013082P05LogH5_exact hBridge32
theorem q11EdgeS001G013082P05LogH3_exact : hsum (q11EdgeS001G013082P05LogY ^ 2) 3 3 = q11EdgeS001G013082P05LogH3 := by
  have hBridge1 : q11EdgeS001G013082P05LogY = N3.frac (187377319465) (2386400575017) := rfl
  have hInt2 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187377319465 : Int) * (187377319465 : Int) * (5694907704441468244550289 : Int) = (35110259849888667886225 : Int) * 2386400575017 * 2386400575017 := rfl
  have hBridge6 : (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) = N3.frac (35110259849888667886225) (5694907704441468244550289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P05LogY ^ 2) = (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) := pow_two q11EdgeS001G013082P05LogY
  have hBridge8 : (q11EdgeS001G013082P05LogY ^ 2) = N3.frac (35110259849888667886225) (5694907704441468244550289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P05LogH3 = N3.frac (119490340390309998037923993929468570311994143280477) (832420659894074364706323189279313461515928149577039) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P05LogH4 = N3.frac (2331851003240931433371452) (20881328249618716896684393) := rfl
  have hInt19 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20881328249618716896684393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118917237127724909243760455611330494502275449939577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35110259849888667886225 : Int) * (2331851003240931433371452 : Int) * (118917237127724909243760455611330494502275449939577 : Int) = (81871894655012684880505474019725115674099048700 : Int) * 5694907704441468244550289 * 20881328249618716896684393 := rfl
  have hBridge23 : ((q11EdgeS001G013082P05LogY ^ 2) * q11EdgeS001G013082P05LogH4) = N3.frac (81871894655012684880505474019725115674099048700) (118917237127724909243760455611330494502275449939577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118917237127724909243760455611330494502275449939577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (832420659894074364706323189279313461515928149577039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 118917237127724909243760455611330494502275449939577 + (81871894655012684880505474019725115674099048700 : Int) * 7) * (832420659894074364706323189279313461515928149577039 : Int) = (119490340390309998037923993929468570311994143280477 : Int) * 7 * 118917237127724909243760455611330494502275449939577 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082P05LogY ^ 2) * q11EdgeS001G013082P05LogH4)) = N3.frac (119490340390309998037923993929468570311994143280477) (832420659894074364706323189279313461515928149577039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (832420659894074364706323189279313461515928149577039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (832420659894074364706323189279313461515928149577039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119490340390309998037923993929468570311994143280477 : Int) * 832420659894074364706323189279313461515928149577039 = (119490340390309998037923993929468570311994143280477 : Int) * 832420659894074364706323189279313461515928149577039 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082P05LogY ^ 2) * q11EdgeS001G013082P05LogH4)) = q11EdgeS001G013082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P05LogY ^ 2) 3 2 q11EdgeS001G013082P05LogH4 q11EdgeS001G013082P05LogH3 q11EdgeS001G013082P05LogH4_exact hBridge32
theorem q11EdgeS001G013082P05LogH2_exact : hsum (q11EdgeS001G013082P05LogY ^ 2) 2 4 = q11EdgeS001G013082P05LogH2 := by
  have hBridge1 : q11EdgeS001G013082P05LogY = N3.frac (187377319465) (2386400575017) := rfl
  have hInt2 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187377319465 : Int) * (187377319465 : Int) * (5694907704441468244550289 : Int) = (35110259849888667886225 : Int) * 2386400575017 * 2386400575017 := rfl
  have hBridge6 : (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) = N3.frac (35110259849888667886225) (5694907704441468244550289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P05LogY ^ 2) = (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) := pow_two q11EdgeS001G013082P05LogY
  have hBridge8 : (q11EdgeS001G013082P05LogY ^ 2) = N3.frac (35110259849888667886225) (5694907704441468244550289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P05LogH2 = N3.frac (680219359124327481095820223857057247348784074044766904738606772423801980128) (3386113449547868007832696997460984858546759113302190175897528096822939438765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P05LogH3 = N3.frac (119490340390309998037923993929468570311994143280477) (832420659894074364706323189279313461515928149577039) := rfl
  have hInt19 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (832420659894074364706323189279313461515928149577039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (677222689909573601566539399492196971709351822660438035179505619364587887753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35110259849888667886225 : Int) * (119490340390309998037923993929468570311994143280477 : Int) * (677222689909573601566539399492196971709351822660438035179505619364587887753 : Int) = (599333842950775905856164872972055127886450276865773911820230611842818475 : Int) * 5694907704441468244550289 * 832420659894074364706323189279313461515928149577039 := rfl
  have hBridge23 : ((q11EdgeS001G013082P05LogY ^ 2) * q11EdgeS001G013082P05LogH3) = N3.frac (599333842950775905856164872972055127886450276865773911820230611842818475) (677222689909573601566539399492196971709351822660438035179505619364587887753) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (677222689909573601566539399492196971709351822660438035179505619364587887753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3386113449547868007832696997460984858546759113302190175897528096822939438765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 677222689909573601566539399492196971709351822660438035179505619364587887753 + (599333842950775905856164872972055127886450276865773911820230611842818475 : Int) * 5) * (3386113449547868007832696997460984858546759113302190175897528096822939438765 : Int) = (680219359124327481095820223857057247348784074044766904738606772423801980128 : Int) * 5 * 677222689909573601566539399492196971709351822660438035179505619364587887753 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082P05LogY ^ 2) * q11EdgeS001G013082P05LogH3)) = N3.frac (680219359124327481095820223857057247348784074044766904738606772423801980128) (3386113449547868007832696997460984858546759113302190175897528096822939438765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3386113449547868007832696997460984858546759113302190175897528096822939438765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3386113449547868007832696997460984858546759113302190175897528096822939438765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (680219359124327481095820223857057247348784074044766904738606772423801980128 : Int) * 3386113449547868007832696997460984858546759113302190175897528096822939438765 = (680219359124327481095820223857057247348784074044766904738606772423801980128 : Int) * 3386113449547868007832696997460984858546759113302190175897528096822939438765 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082P05LogY ^ 2) * q11EdgeS001G013082P05LogH3)) = q11EdgeS001G013082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P05LogY ^ 2) 2 3 q11EdgeS001G013082P05LogH3 q11EdgeS001G013082P05LogH2 q11EdgeS001G013082P05LogH3_exact hBridge32
theorem q11EdgeS001G013082P05LogH1_exact : hsum (q11EdgeS001G013082P05LogY ^ 2) 1 5 = q11EdgeS001G013082P05LogH1 := by
  have hBridge1 : q11EdgeS001G013082P05LogY = N3.frac (187377319465) (2386400575017) := rfl
  have hInt2 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187377319465 : Int) * (187377319465 : Int) * (5694907704441468244550289 : Int) = (35110259849888667886225 : Int) * 2386400575017 * 2386400575017 := rfl
  have hBridge6 : (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) = N3.frac (35110259849888667886225) (5694907704441468244550289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P05LogY ^ 2) = (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) := pow_two q11EdgeS001G013082P05LogY
  have hBridge8 : (q11EdgeS001G013082P05LogY ^ 2) = N3.frac (35110259849888667886225) (5694907704441468244550289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P05LogH1 = N3.frac (1290350107153624668211842934141945935223761037219283359832969333162717392158136204626747970474890899) (3856720714388606079000315868267631367556141832125177149451460067432179503259558927476505719895710617) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P05LogH2 = N3.frac (680219359124327481095820223857057247348784074044766904738606772423801980128) (3386113449547868007832696997460984858546759113302190175897528096822939438765) := rfl
  have hInt19 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3386113449547868007832696997460984858546759113302190175897528096822939438765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3856720714388606079000315868267631367556141832125177149451460067432179503259558927476505719895710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35110259849888667886225 : Int) * (680219359124327481095820223857057247348784074044766904738606772423801980128 : Int) * (3856720714388606079000315868267631367556141832125177149451460067432179503259558927476505719895710617 : Int) = (4776535690755975211737644719402146038380426510890976682482644018657557738283228801246063842987360 : Int) * 5694907704441468244550289 * 3386113449547868007832696997460984858546759113302190175897528096822939438765 := rfl
  have hBridge23 : ((q11EdgeS001G013082P05LogY ^ 2) * q11EdgeS001G013082P05LogH2) = N3.frac (4776535690755975211737644719402146038380426510890976682482644018657557738283228801246063842987360) (3856720714388606079000315868267631367556141832125177149451460067432179503259558927476505719895710617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3856720714388606079000315868267631367556141832125177149451460067432179503259558927476505719895710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3856720714388606079000315868267631367556141832125177149451460067432179503259558927476505719895710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3856720714388606079000315868267631367556141832125177149451460067432179503259558927476505719895710617 + (4776535690755975211737644719402146038380426510890976682482644018657557738283228801246063842987360 : Int) * 3) * (3856720714388606079000315868267631367556141832125177149451460067432179503259558927476505719895710617 : Int) = (1290350107153624668211842934141945935223761037219283359832969333162717392158136204626747970474890899 : Int) * 3 * 3856720714388606079000315868267631367556141832125177149451460067432179503259558927476505719895710617 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082P05LogY ^ 2) * q11EdgeS001G013082P05LogH2)) = N3.frac (1290350107153624668211842934141945935223761037219283359832969333162717392158136204626747970474890899) (3856720714388606079000315868267631367556141832125177149451460067432179503259558927476505719895710617) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3856720714388606079000315868267631367556141832125177149451460067432179503259558927476505719895710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3856720714388606079000315868267631367556141832125177149451460067432179503259558927476505719895710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1290350107153624668211842934141945935223761037219283359832969333162717392158136204626747970474890899 : Int) * 3856720714388606079000315868267631367556141832125177149451460067432179503259558927476505719895710617 = (1290350107153624668211842934141945935223761037219283359832969333162717392158136204626747970474890899 : Int) * 3856720714388606079000315868267631367556141832125177149451460067432179503259558927476505719895710617 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082P05LogY ^ 2) * q11EdgeS001G013082P05LogH2)) = q11EdgeS001G013082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P05LogY ^ 2) 1 4 q11EdgeS001G013082P05LogH2 q11EdgeS001G013082P05LogH1 q11EdgeS001G013082P05LogH2_exact hBridge32
theorem q11EdgeS001G013082P05LogH0_exact : hsum (q11EdgeS001G013082P05LogY ^ 2) 0 6 = q11EdgeS001G013082P05LogH0 := by
  have hBridge1 : q11EdgeS001G013082P05LogY = N3.frac (187377319465) (2386400575017) := rfl
  have hInt2 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187377319465 : Int) * (187377319465 : Int) * (5694907704441468244550289 : Int) = (35110259849888667886225 : Int) * 2386400575017 * 2386400575017 := rfl
  have hBridge6 : (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) = N3.frac (35110259849888667886225) (5694907704441468244550289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P05LogY ^ 2) = (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) := pow_two q11EdgeS001G013082P05LogY
  have hBridge8 : (q11EdgeS001G013082P05LogY ^ 2) = N3.frac (35110259849888667886225) (5694907704441468244550289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P05LogH0 = N3.frac (22008973037810171581187354530617114532390990329948015474090863285703255139787646388074752058422032318946160397570489067684588) (21963668510250676132622005901134969381343979132993801144440225789083471798223655631171906085830924223368327453314837247718313) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P05LogH1 = N3.frac (1290350107153624668211842934141945935223761037219283359832969333162717392158136204626747970474890899) (3856720714388606079000315868267631367556141832125177149451460067432179503259558927476505719895710617) := rfl
  have hInt19 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3856720714388606079000315868267631367556141832125177149451460067432179503259558927476505719895710617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21963668510250676132622005901134969381343979132993801144440225789083471798223655631171906085830924223368327453314837247718313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35110259849888667886225 : Int) * (1290350107153624668211842934141945935223761037219283359832969333162717392158136204626747970474890899 : Int) * (21963668510250676132622005901134969381343979132993801144440225789083471798223655631171906085830924223368327453314837247718313 : Int) = (45304527559495448565348629482145151047011196954214329650637496619783341563990756902845972591108095577832944255651819966275 : Int) * 5694907704441468244550289 * 3856720714388606079000315868267631367556141832125177149451460067432179503259558927476505719895710617 := rfl
  have hBridge23 : ((q11EdgeS001G013082P05LogY ^ 2) * q11EdgeS001G013082P05LogH1) = N3.frac (45304527559495448565348629482145151047011196954214329650637496619783341563990756902845972591108095577832944255651819966275) (21963668510250676132622005901134969381343979132993801144440225789083471798223655631171906085830924223368327453314837247718313) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21963668510250676132622005901134969381343979132993801144440225789083471798223655631171906085830924223368327453314837247718313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21963668510250676132622005901134969381343979132993801144440225789083471798223655631171906085830924223368327453314837247718313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21963668510250676132622005901134969381343979132993801144440225789083471798223655631171906085830924223368327453314837247718313 + (45304527559495448565348629482145151047011196954214329650637496619783341563990756902845972591108095577832944255651819966275 : Int) * 1) * (21963668510250676132622005901134969381343979132993801144440225789083471798223655631171906085830924223368327453314837247718313 : Int) = (22008973037810171581187354530617114532390990329948015474090863285703255139787646388074752058422032318946160397570489067684588 : Int) * 1 * 21963668510250676132622005901134969381343979132993801144440225789083471798223655631171906085830924223368327453314837247718313 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082P05LogY ^ 2) * q11EdgeS001G013082P05LogH1)) = N3.frac (22008973037810171581187354530617114532390990329948015474090863285703255139787646388074752058422032318946160397570489067684588) (21963668510250676132622005901134969381343979132993801144440225789083471798223655631171906085830924223368327453314837247718313) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21963668510250676132622005901134969381343979132993801144440225789083471798223655631171906085830924223368327453314837247718313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21963668510250676132622005901134969381343979132993801144440225789083471798223655631171906085830924223368327453314837247718313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22008973037810171581187354530617114532390990329948015474090863285703255139787646388074752058422032318946160397570489067684588 : Int) * 21963668510250676132622005901134969381343979132993801144440225789083471798223655631171906085830924223368327453314837247718313 = (22008973037810171581187354530617114532390990329948015474090863285703255139787646388074752058422032318946160397570489067684588 : Int) * 21963668510250676132622005901134969381343979132993801144440225789083471798223655631171906085830924223368327453314837247718313 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082P05LogY ^ 2) * q11EdgeS001G013082P05LogH1)) = q11EdgeS001G013082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P05LogY ^ 2) 0 5 q11EdgeS001G013082P05LogH1 q11EdgeS001G013082P05LogH0 q11EdgeS001G013082P05LogH1_exact hBridge32
theorem q11EdgeS001G013082P05LogP0_exact : (q11EdgeS001G013082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G013082P05LogP0 := by
  have hBridge1 : q11EdgeS001G013082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G013082P05LogP1_exact : (q11EdgeS001G013082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G013082P05LogP1 := by
  have hBridge1 : q11EdgeS001G013082P05LogP1 = N3.frac (35110259849888667886225) (5694907704441468244550289) := rfl
  have hBridge2 : q11EdgeS001G013082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082P05LogY = N3.frac (187377319465) (2386400575017) := rfl
  have hInt4 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187377319465 : Int) * (187377319465 : Int) * (5694907704441468244550289 : Int) = (35110259849888667886225 : Int) * 2386400575017 * 2386400575017 := rfl
  have hBridge8 : (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) = N3.frac (35110259849888667886225) (5694907704441468244550289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P05LogY ^ 2) = (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) := pow_two q11EdgeS001G013082P05LogY
  have hBridge10 : (q11EdgeS001G013082P05LogY ^ 2) = N3.frac (35110259849888667886225) (5694907704441468244550289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35110259849888667886225 : Int) * (5694907704441468244550289 : Int) = (35110259849888667886225 : Int) * 1 * 5694907704441468244550289 := rfl
  have hBridge15 : (q11EdgeS001G013082P05LogP0 * (q11EdgeS001G013082P05LogY ^ 2)) = N3.frac (35110259849888667886225) (5694907704441468244550289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35110259849888667886225 : Int) * 5694907704441468244550289 = (35110259849888667886225 : Int) * 5694907704441468244550289 := rfl
  have hBridge19 : (q11EdgeS001G013082P05LogP0 * (q11EdgeS001G013082P05LogY ^ 2)) = q11EdgeS001G013082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P05LogY ^ 2) 0 q11EdgeS001G013082P05LogP0 q11EdgeS001G013082P05LogP1 q11EdgeS001G013082P05LogP0_exact hBridge19
theorem q11EdgeS001G013082P05LogP2_exact : (q11EdgeS001G013082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G013082P05LogP2 := by
  have hBridge1 : q11EdgeS001G013082P05LogP2 = N3.frac (1232730346726704223611432365972057609544750625) (32431973762106793430116487893999225773347849983521) := rfl
  have hBridge2 : q11EdgeS001G013082P05LogP1 = N3.frac (35110259849888667886225) (5694907704441468244550289) := rfl
  have hBridge3 : q11EdgeS001G013082P05LogY = N3.frac (187377319465) (2386400575017) := rfl
  have hInt4 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187377319465 : Int) * (187377319465 : Int) * (5694907704441468244550289 : Int) = (35110259849888667886225 : Int) * 2386400575017 * 2386400575017 := rfl
  have hBridge8 : (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) = N3.frac (35110259849888667886225) (5694907704441468244550289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P05LogY ^ 2) = (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) := pow_two q11EdgeS001G013082P05LogY
  have hBridge10 : (q11EdgeS001G013082P05LogY ^ 2) = N3.frac (35110259849888667886225) (5694907704441468244550289) := hBridge9.trans hBridge8
  have hInt11 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32431973762106793430116487893999225773347849983521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35110259849888667886225 : Int) * (35110259849888667886225 : Int) * (32431973762106793430116487893999225773347849983521 : Int) = (1232730346726704223611432365972057609544750625 : Int) * 5694907704441468244550289 * 5694907704441468244550289 := rfl
  have hBridge15 : (q11EdgeS001G013082P05LogP1 * (q11EdgeS001G013082P05LogY ^ 2)) = N3.frac (1232730346726704223611432365972057609544750625) (32431973762106793430116487893999225773347849983521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32431973762106793430116487893999225773347849983521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32431973762106793430116487893999225773347849983521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1232730346726704223611432365972057609544750625 : Int) * 32431973762106793430116487893999225773347849983521 = (1232730346726704223611432365972057609544750625 : Int) * 32431973762106793430116487893999225773347849983521 := rfl
  have hBridge19 : (q11EdgeS001G013082P05LogP1 * (q11EdgeS001G013082P05LogY ^ 2)) = q11EdgeS001G013082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P05LogY ^ 2) 1 q11EdgeS001G013082P05LogP1 q11EdgeS001G013082P05LogP2 q11EdgeS001G013082P05LogP1_exact hBridge19
theorem q11EdgeS001G013082P05LogP3_exact : (q11EdgeS001G013082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G013082P05LogP3 := by
  have hBridge1 : q11EdgeS001G013082P05LogP3 = N3.frac (43281482798417939749874223166525359480726916090943215547463497640625) (184697097248065527699965290770599174102550497089210373230774259826705787569) := rfl
  have hBridge2 : q11EdgeS001G013082P05LogP2 = N3.frac (1232730346726704223611432365972057609544750625) (32431973762106793430116487893999225773347849983521) := rfl
  have hBridge3 : q11EdgeS001G013082P05LogY = N3.frac (187377319465) (2386400575017) := rfl
  have hInt4 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187377319465 : Int) * (187377319465 : Int) * (5694907704441468244550289 : Int) = (35110259849888667886225 : Int) * 2386400575017 * 2386400575017 := rfl
  have hBridge8 : (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) = N3.frac (35110259849888667886225) (5694907704441468244550289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P05LogY ^ 2) = (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) := pow_two q11EdgeS001G013082P05LogY
  have hBridge10 : (q11EdgeS001G013082P05LogY ^ 2) = N3.frac (35110259849888667886225) (5694907704441468244550289) := hBridge9.trans hBridge8
  have hInt11 : (32431973762106793430116487893999225773347849983521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (184697097248065527699965290770599174102550497089210373230774259826705787569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1232730346726704223611432365972057609544750625 : Int) * (35110259849888667886225 : Int) * (184697097248065527699965290770599174102550497089210373230774259826705787569 : Int) = (43281482798417939749874223166525359480726916090943215547463497640625 : Int) * 32431973762106793430116487893999225773347849983521 * 5694907704441468244550289 := rfl
  have hBridge15 : (q11EdgeS001G013082P05LogP2 * (q11EdgeS001G013082P05LogY ^ 2)) = N3.frac (43281482798417939749874223166525359480726916090943215547463497640625) (184697097248065527699965290770599174102550497089210373230774259826705787569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184697097248065527699965290770599174102550497089210373230774259826705787569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (184697097248065527699965290770599174102550497089210373230774259826705787569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43281482798417939749874223166525359480726916090943215547463497640625 : Int) * 184697097248065527699965290770599174102550497089210373230774259826705787569 = (43281482798417939749874223166525359480726916090943215547463497640625 : Int) * 184697097248065527699965290770599174102550497089210373230774259826705787569 := rfl
  have hBridge19 : (q11EdgeS001G013082P05LogP2 * (q11EdgeS001G013082P05LogY ^ 2)) = q11EdgeS001G013082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P05LogY ^ 2) 2 q11EdgeS001G013082P05LogP2 q11EdgeS001G013082P05LogP3 q11EdgeS001G013082P05LogP2_exact hBridge19
theorem q11EdgeS001G013082P05LogP4_exact : (q11EdgeS001G013082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G013082P05LogP4 := by
  have hBridge1 : q11EdgeS001G013082P05LogP4 = N3.frac (1519624107740940414552463808735361100927467748749031465524061642231811111374264493437890625) (1051832922105983476090995236800263100242584136034139222577670927481503500888970616584501559971557441) := rfl
  have hBridge2 : q11EdgeS001G013082P05LogP3 = N3.frac (43281482798417939749874223166525359480726916090943215547463497640625) (184697097248065527699965290770599174102550497089210373230774259826705787569) := rfl
  have hBridge3 : q11EdgeS001G013082P05LogY = N3.frac (187377319465) (2386400575017) := rfl
  have hInt4 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187377319465 : Int) * (187377319465 : Int) * (5694907704441468244550289 : Int) = (35110259849888667886225 : Int) * 2386400575017 * 2386400575017 := rfl
  have hBridge8 : (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) = N3.frac (35110259849888667886225) (5694907704441468244550289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P05LogY ^ 2) = (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) := pow_two q11EdgeS001G013082P05LogY
  have hBridge10 : (q11EdgeS001G013082P05LogY ^ 2) = N3.frac (35110259849888667886225) (5694907704441468244550289) := hBridge9.trans hBridge8
  have hInt11 : (184697097248065527699965290770599174102550497089210373230774259826705787569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1051832922105983476090995236800263100242584136034139222577670927481503500888970616584501559971557441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43281482798417939749874223166525359480726916090943215547463497640625 : Int) * (35110259849888667886225 : Int) * (1051832922105983476090995236800263100242584136034139222577670927481503500888970616584501559971557441 : Int) = (1519624107740940414552463808735361100927467748749031465524061642231811111374264493437890625 : Int) * 184697097248065527699965290770599174102550497089210373230774259826705787569 * 5694907704441468244550289 := rfl
  have hBridge15 : (q11EdgeS001G013082P05LogP3 * (q11EdgeS001G013082P05LogY ^ 2)) = N3.frac (1519624107740940414552463808735361100927467748749031465524061642231811111374264493437890625) (1051832922105983476090995236800263100242584136034139222577670927481503500888970616584501559971557441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1051832922105983476090995236800263100242584136034139222577670927481503500888970616584501559971557441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1051832922105983476090995236800263100242584136034139222577670927481503500888970616584501559971557441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1519624107740940414552463808735361100927467748749031465524061642231811111374264493437890625 : Int) * 1051832922105983476090995236800263100242584136034139222577670927481503500888970616584501559971557441 = (1519624107740940414552463808735361100927467748749031465524061642231811111374264493437890625 : Int) * 1051832922105983476090995236800263100242584136034139222577670927481503500888970616584501559971557441 := rfl
  have hBridge19 : (q11EdgeS001G013082P05LogP3 * (q11EdgeS001G013082P05LogY ^ 2)) = q11EdgeS001G013082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P05LogY ^ 2) 3 q11EdgeS001G013082P05LogP3 q11EdgeS001G013082P05LogP4 q11EdgeS001G013082P05LogP3_exact hBridge19
theorem q11EdgeS001G013082P05LogP5_exact : (q11EdgeS001G013082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G013082P05LogP5 := by
  have hBridge1 : q11EdgeS001G013082P05LogP5 = N3.frac (53354397296939631474245478545960777570684773600118841092949750401135842235714651627657130868438536270041494140625) (5990091411886548036169637973036809831275630672634673039392788851568219581333724263046883477953888424554998396358591976650449) := rfl
  have hBridge2 : q11EdgeS001G013082P05LogP4 = N3.frac (1519624107740940414552463808735361100927467748749031465524061642231811111374264493437890625) (1051832922105983476090995236800263100242584136034139222577670927481503500888970616584501559971557441) := rfl
  have hBridge3 : q11EdgeS001G013082P05LogY = N3.frac (187377319465) (2386400575017) := rfl
  have hInt4 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187377319465 : Int) * (187377319465 : Int) * (5694907704441468244550289 : Int) = (35110259849888667886225 : Int) * 2386400575017 * 2386400575017 := rfl
  have hBridge8 : (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) = N3.frac (35110259849888667886225) (5694907704441468244550289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P05LogY ^ 2) = (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) := pow_two q11EdgeS001G013082P05LogY
  have hBridge10 : (q11EdgeS001G013082P05LogY ^ 2) = N3.frac (35110259849888667886225) (5694907704441468244550289) := hBridge9.trans hBridge8
  have hInt11 : (1051832922105983476090995236800263100242584136034139222577670927481503500888970616584501559971557441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5990091411886548036169637973036809831275630672634673039392788851568219581333724263046883477953888424554998396358591976650449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1519624107740940414552463808735361100927467748749031465524061642231811111374264493437890625 : Int) * (35110259849888667886225 : Int) * (5990091411886548036169637973036809831275630672634673039392788851568219581333724263046883477953888424554998396358591976650449 : Int) = (53354397296939631474245478545960777570684773600118841092949750401135842235714651627657130868438536270041494140625 : Int) * 1051832922105983476090995236800263100242584136034139222577670927481503500888970616584501559971557441 * 5694907704441468244550289 := rfl
  have hBridge15 : (q11EdgeS001G013082P05LogP4 * (q11EdgeS001G013082P05LogY ^ 2)) = N3.frac (53354397296939631474245478545960777570684773600118841092949750401135842235714651627657130868438536270041494140625) (5990091411886548036169637973036809831275630672634673039392788851568219581333724263046883477953888424554998396358591976650449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5990091411886548036169637973036809831275630672634673039392788851568219581333724263046883477953888424554998396358591976650449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5990091411886548036169637973036809831275630672634673039392788851568219581333724263046883477953888424554998396358591976650449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53354397296939631474245478545960777570684773600118841092949750401135842235714651627657130868438536270041494140625 : Int) * 5990091411886548036169637973036809831275630672634673039392788851568219581333724263046883477953888424554998396358591976650449 = (53354397296939631474245478545960777570684773600118841092949750401135842235714651627657130868438536270041494140625 : Int) * 5990091411886548036169637973036809831275630672634673039392788851568219581333724263046883477953888424554998396358591976650449 := rfl
  have hBridge19 : (q11EdgeS001G013082P05LogP4 * (q11EdgeS001G013082P05LogY ^ 2)) = q11EdgeS001G013082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P05LogY ^ 2) 4 q11EdgeS001G013082P05LogP4 q11EdgeS001G013082P05LogP5 q11EdgeS001G013082P05LogP4_exact hBridge19
theorem q11EdgeS001G013082P05LogP6_exact : (q11EdgeS001G013082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G013082P05LogP6 := by
  have hBridge1 : q11EdgeS001G013082P05LogP6 = N3.frac (1873286753229748012993737898925685799815035916683405556335215192406439729082529261622250277532888359564271565882985467656614941650390625) (34113017731861374725449858445243367778062562959165543467842492200269505088040097829755857645369968875427405437090179925142419231937231942080554929761) := rfl
  have hBridge2 : q11EdgeS001G013082P05LogP5 = N3.frac (53354397296939631474245478545960777570684773600118841092949750401135842235714651627657130868438536270041494140625) (5990091411886548036169637973036809831275630672634673039392788851568219581333724263046883477953888424554998396358591976650449) := rfl
  have hBridge3 : q11EdgeS001G013082P05LogY = N3.frac (187377319465) (2386400575017) := rfl
  have hInt4 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187377319465 : Int) * (187377319465 : Int) * (5694907704441468244550289 : Int) = (35110259849888667886225 : Int) * 2386400575017 * 2386400575017 := rfl
  have hBridge8 : (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) = N3.frac (35110259849888667886225) (5694907704441468244550289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P05LogY ^ 2) = (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) := pow_two q11EdgeS001G013082P05LogY
  have hBridge10 : (q11EdgeS001G013082P05LogY ^ 2) = N3.frac (35110259849888667886225) (5694907704441468244550289) := hBridge9.trans hBridge8
  have hInt11 : (5990091411886548036169637973036809831275630672634673039392788851568219581333724263046883477953888424554998396358591976650449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34113017731861374725449858445243367778062562959165543467842492200269505088040097829755857645369968875427405437090179925142419231937231942080554929761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53354397296939631474245478545960777570684773600118841092949750401135842235714651627657130868438536270041494140625 : Int) * (35110259849888667886225 : Int) * (34113017731861374725449858445243367778062562959165543467842492200269505088040097829755857645369968875427405437090179925142419231937231942080554929761 : Int) = (1873286753229748012993737898925685799815035916683405556335215192406439729082529261622250277532888359564271565882985467656614941650390625 : Int) * 5990091411886548036169637973036809831275630672634673039392788851568219581333724263046883477953888424554998396358591976650449 * 5694907704441468244550289 := rfl
  have hBridge15 : (q11EdgeS001G013082P05LogP5 * (q11EdgeS001G013082P05LogY ^ 2)) = N3.frac (1873286753229748012993737898925685799815035916683405556335215192406439729082529261622250277532888359564271565882985467656614941650390625) (34113017731861374725449858445243367778062562959165543467842492200269505088040097829755857645369968875427405437090179925142419231937231942080554929761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34113017731861374725449858445243367778062562959165543467842492200269505088040097829755857645369968875427405437090179925142419231937231942080554929761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34113017731861374725449858445243367778062562959165543467842492200269505088040097829755857645369968875427405437090179925142419231937231942080554929761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1873286753229748012993737898925685799815035916683405556335215192406439729082529261622250277532888359564271565882985467656614941650390625 : Int) * 34113017731861374725449858445243367778062562959165543467842492200269505088040097829755857645369968875427405437090179925142419231937231942080554929761 = (1873286753229748012993737898925685799815035916683405556335215192406439729082529261622250277532888359564271565882985467656614941650390625 : Int) * 34113017731861374725449858445243367778062562959165543467842492200269505088040097829755857645369968875427405437090179925142419231937231942080554929761 := rfl
  have hBridge19 : (q11EdgeS001G013082P05LogP5 * (q11EdgeS001G013082P05LogY ^ 2)) = q11EdgeS001G013082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P05LogY ^ 2) 5 q11EdgeS001G013082P05LogP5 q11EdgeS001G013082P05LogP6 q11EdgeS001G013082P05LogP5_exact hBridge19
def q11EdgeS001G013082P05LogPositive : QI := ⟨((935144217161 : Rat) / 1099511627776), ((467572108581 : Rat) / 549755813888)⟩
theorem q11EdgeS001G013082P05LogPositive_exact : logPos q11EdgeS001G013082P05LogArgument q11EdgeS001G013082P05LogK = q11EdgeS001G013082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G013082P05LogArgument q11EdgeS001G013082P05LogK q11EdgeS001G013082P05LogDown q11EdgeS001G013082P05LogUp q11EdgeS001G013082P05LogY q11EdgeS001G013082P05LogH0 q11EdgeS001G013082P05LogP6 q11EdgeS001G013082P05LogPositive
    q11EdgeS001G013082P05LogDown_exact q11EdgeS001G013082P05LogUp_exact q11EdgeS001G013082P05LogY_exact q11EdgeS001G013082P05LogH0_exact q11EdgeS001G013082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P05LogDown = N3.frac (1286888947241) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G013082P05LogUp = N3.frac (643444473621) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G013082P05LogY = N3.frac (187377319465) (2386400575017) := rfl
  have hBridge7 : q11EdgeS001G013082P05LogH0 = N3.frac (22008973037810171581187354530617114532390990329948015474090863285703255139787646388074752058422032318946160397570489067684588) (21963668510250676132622005901134969381343979132993801144440225789083471798223655631171906085830924223368327453314837247718313) := rfl
  have hBridge8 : q11EdgeS001G013082P05LogP6 = N3.frac (1873286753229748012993737898925685799815035916683405556335215192406439729082529261622250277532888359564271565882985467656614941650390625) (34113017731861374725449858445243367778062562959165543467842492200269505088040097829755857645369968875427405437090179925142419231937231942080554929761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1286888947241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1286888947240 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G013082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2386400575017 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2386400575016 rfl
  have hInt15 : (0 : Int) * 2386400575017 ≤ (187377319465 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187377319465 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G013082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21963668510250676132622005901134969381343979132993801144440225789083471798223655631171906085830924223368327453314837247718313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52414111162344989281702192634376458184565960555247256167788707495654109660691634797400426752802839322886730783176074830692751814441186321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (187377319465 : Int) * (22008973037810171581187354530617114532390990329948015474090863285703255139787646388074752058422032318946160397570489067684588 : Int) * (52414111162344989281702192634376458184565960555247256167788707495654109660691634797400426752802839322886730783176074830692751814441186321 : Int) = (4123982372002328044394607113901658193332320685342395052331487120322858405518393049518736182751611493621729468950696939891825053532905420 : Int) * 2386400575017 * 21963668510250676132622005901134969381343979132993801144440225789083471798223655631171906085830924223368327453314837247718313 := rfl
  have hBridge21 : (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogH0) = N3.frac (4123982372002328044394607113901658193332320685342395052331487120322858405518393049518736182751611493621729468950696939891825053532905420) (52414111162344989281702192634376458184565960555247256167788707495654109660691634797400426752802839322886730783176074830692751814441186321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (52414111162344989281702192634376458184565960555247256167788707495654109660691634797400426752802839322886730783176074830692751814441186321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (52414111162344989281702192634376458184565960555247256167788707495654109660691634797400426752802839322886730783176074830692751814441186321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4123982372002328044394607113901658193332320685342395052331487120322858405518393049518736182751611493621729468950696939891825053532905420 : Int) * (52414111162344989281702192634376458184565960555247256167788707495654109660691634797400426752802839322886730783176074830692751814441186321 : Int) = (8247964744004656088789214227803316386664641370684790104662974240645716811036786099037472365503222987243458937901393879783650107065810840 : Int) * 1 * 52414111162344989281702192634376458184565960555247256167788707495654109660691634797400426752802839322886730783176074830692751814441186321 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogH0)) = N3.frac (8247964744004656088789214227803316386664641370684790104662974240645716811036786099037472365503222987243458937901393879783650107065810840) (52414111162344989281702192634376458184565960555247256167788707495654109660691634797400426752802839322886730783176074830692751814441186321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34113017731861374725449858445243367778062562959165543467842492200269505088040097829755857645369968875427405437090179925142419231937231942080554929761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (81407325130879101766545652697730026474074109883953418022152631635109484464468896670482312457634889392023353176712397592643859270713489797432335923716104446380937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187377319465 : Int) * (1873286753229748012993737898925685799815035916683405556335215192406439729082529261622250277532888359564271565882985467656614941650390625 : Int) * (81407325130879101766545652697730026474074109883953418022152631635109484464468896670482312457634889392023353176712397592643859270713489797432335923716104446380937 : Int) = (351011450409483113972176597331476108406156022870835606193579671737062899239565136805202954405464934194254301400471962781045962842117578482666015625 : Int) * 2386400575017 * 34113017731861374725449858445243367778062562959165543467842492200269505088040097829755857645369968875427405437090179925142419231937231942080554929761 := rfl
  have hBridge31 : (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogP6) = N3.frac (351011450409483113972176597331476108406156022870835606193579671737062899239565136805202954405464934194254301400471962781045962842117578482666015625) (81407325130879101766545652697730026474074109883953418022152631635109484464468896670482312457634889392023353176712397592643859270713489797432335923716104446380937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2386400575017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (187377319465 : Int) * (187377319465 : Int) * (5694907704441468244550289 : Int) = (35110259849888667886225 : Int) * 2386400575017 * 2386400575017 := rfl
  have hBridge36 : (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) = N3.frac (35110259849888667886225) (5694907704441468244550289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G013082P05LogY ^ 2) = (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogY) := pow_two q11EdgeS001G013082P05LogY
  have hBridge38 : (q11EdgeS001G013082P05LogY ^ 2) = N3.frac (35110259849888667886225) (5694907704441468244550289) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5694907704441468244550289 - (35110259849888667886225 : Int) * 1) * (5694907704441468244550289 : Int) = (5659797444591579576664064 : Int) * 1 * 5694907704441468244550289 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G013082P05LogY ^ 2)) = N3.frac (5659797444591579576664064) (5694907704441468244550289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (81407325130879101766545652697730026474074109883953418022152631635109484464468896670482312457634889392023353176712397592643859270713489797432335923716104446380937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5694907704441468244550289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (80905432477412497384207828931221335056197728220024110071903254970462812724550475142354155919436340899916387384783306503697765565777758769714471657896159595200512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5659797444591579576664064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (351011450409483113972176597331476108406156022870835606193579671737062899239565136805202954405464934194254301400471962781045962842117578482666015625 : Int) * 5694907704441468244550289 * (80905432477412497384207828931221335056197728220024110071903254970462812724550475142354155919436340899916387384783306503697765565777758769714471657896159595200512 : Int) = (351011450409483113972176597331476108406156022870835606193579671737062899239565136805202954405464934194254301400471962781045962842117578482666015625 : Int) * 81407325130879101766545652697730026474074109883953418022152631635109484464468896670482312457634889392023353176712397592643859270713489797432335923716104446380937 * (5659797444591579576664064 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogP6) / ((1 : Rat) - (q11EdgeS001G013082P05LogY ^ 2))) = N3.frac (351011450409483113972176597331476108406156022870835606193579671737062899239565136805202954405464934194254301400471962781045962842117578482666015625) (80905432477412497384207828931221335056197728220024110071903254970462812724550475142354155919436340899916387384783306503697765565777758769714471657896159595200512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (80905432477412497384207828931221335056197728220024110071903254970462812724550475142354155919436340899916387384783306503697765565777758769714471657896159595200512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40452716238706248692103914465610667528098864110012055035951627485231406362275237571177077959718170449958193692391653251848882782888879384857235828948079797600256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (351011450409483113972176597331476108406156022870835606193579671737062899239565136805202954405464934194254301400471962781045962842117578482666015625 : Int) * (40452716238706248692103914465610667528098864110012055035951627485231406362275237571177077959718170449958193692391653251848882782888879384857235828948079797600256 : Int) = (351011450409483113972176597331476108406156022870835606193579671737062899239565136805202954405464934194254301400471962781045962842117578482666015625 : Int) * 1 * 80905432477412497384207828931221335056197728220024110071903254970462812724550475142354155919436340899916387384783306503697765565777758769714471657896159595200512 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogP6) / ((1 : Rat) - (q11EdgeS001G013082P05LogY ^ 2)))) = N3.frac (351011450409483113972176597331476108406156022870835606193579671737062899239565136805202954405464934194254301400471962781045962842117578482666015625) (40452716238706248692103914465610667528098864110012055035951627485231406362275237571177077959718170449958193692391653251848882782888879384857235828948079797600256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G013082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G013082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G013082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G013082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((643444473621 : Int) * 1099511627776 - (1286888947241 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G013082P05LogUp - q11EdgeS001G013082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1286888947241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1286888947241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1286888947241 : Int) = (1 : Int) * 1099511627776 * (1286888947241 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G013082P05LogUp - q11EdgeS001G013082P05LogDown) / q11EdgeS001G013082P05LogDown) = N3.frac (1) (1286888947241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (52414111162344989281702192634376458184565960555247256167788707495654109660691634797400426752802839322886730783176074830692751814441186321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40452716238706248692103914465610667528098864110012055035951627485231406362275237571177077959718170449958193692391653251848882782888879384857235828948079797600256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (444979878625768735613143059121717342809087505210132605395467902337545469985027613282947857556899874949540130616308185770337710611777673233429594118428877773602816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((8247964744004656088789214227803316386664641370684790104662974240645716811036786099037472365503222987243458937901393879783650107065810840 : Int) * 40452716238706248692103914465610667528098864110012055035951627485231406362275237571177077959718170449958193692391653251848882782888879384857235828948079797600256 - (351011450409483113972176597331476108406156022870835606193579671737062899239565136805202954405464934194254301400471962781045962842117578482666015625 : Int) * 52414111162344989281702192634376458184565960555247256167788707495654109660691634797400426752802839322886730783176074830692751814441186321) * (444979878625768735613143059121717342809087505210132605395467902337545469985027613282947857556899874949540130616308185770337710611777673233429594118428877773602816 : Int) = (70022714671794630394585442473872446258185294249858532763704164991720487568956184403212947209152226974196400734932465585526649887876449183620471354919622348308765 : Int) * 52414111162344989281702192634376458184565960555247256167788707495654109660691634797400426752802839322886730783176074830692751814441186321 * 40452716238706248692103914465610667528098864110012055035951627485231406362275237571177077959718170449958193692391653251848882782888879384857235828948079797600256 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogP6) / ((1 : Rat) - (q11EdgeS001G013082P05LogY ^ 2))))) = N3.frac (70022714671794630394585442473872446258185294249858532763704164991720487568956184403212947209152226974196400734932465585526649887876449183620471354919622348308765) (444979878625768735613143059121717342809087505210132605395467902337545469985027613282947857556899874949540130616308185770337710611777673233429594118428877773602816) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G013082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (444979878625768735613143059121717342809087505210132605395467902337545469985027613282947857556899874949540130616308185770337710611777673233429594118428877773602816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (212182940781483047300883798180445357708495857815805723855718566101811156265748793260072640207719743227739396389154522786301474862946354500498578128065527808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((70022714671794630394585442473872446258185294249858532763704164991720487568956184403212947209152226974196400734932465585526649887876449183620471354919622348308765 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 444979878625768735613143059121717342809087505210132605395467902337545469985027613282947857556899874949540130616308185770337710611777673233429594118428877773602816) * (212182940781483047300883798180445357708495857815805723855718566101811156265748793260072640207719743227739396389154522786301474862946354500498578128065527808000000000000000000000 : Int) = (180463439439369631118033554197812250440212973901341828672381318859706485955591942090745816249260102323245204320128918773155042473548833866800751614455336548983867958692065658561 : Int) * 444979878625768735613143059121717342809087505210132605395467902337545469985027613282947857556899874949540130616308185770337710611777673233429594118428877773602816 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogP6) / ((1 : Rat) - (q11EdgeS001G013082P05LogY ^ 2))))) + ((q11EdgeS001G013082P05LogK : Rat) * L2.lo)) = N3.frac (180463439439369631118033554197812250440212973901341828672381318859706485955591942090745816249260102323245204320128918773155042473548833866800751614455336548983867958692065658561) (212182940781483047300883798180445357708495857815805723855718566101811156265748793260072640207719743227739396389154522786301474862946354500498578128065527808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (52414111162344989281702192634376458184565960555247256167788707495654109660691634797400426752802839322886730783176074830692751814441186321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40452716238706248692103914465610667528098864110012055035951627485231406362275237571177077959718170449958193692391653251848882782888879384857235828948079797600256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (444979878625768735613143059121717342809087505210132605395467902337545469985027613282947857556899874949540130616308185770337710611777673233429594118428877773602816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((8247964744004656088789214227803316386664641370684790104662974240645716811036786099037472365503222987243458937901393879783650107065810840 : Int) * 40452716238706248692103914465610667528098864110012055035951627485231406362275237571177077959718170449958193692391653251848882782888879384857235828948079797600256 + (351011450409483113972176597331476108406156022870835606193579671737062899239565136805202954405464934194254301400471962781045962842117578482666015625 : Int) * 52414111162344989281702192634376458184565960555247256167788707495654109660691634797400426752802839322886730783176074830692751814441186321) * (444979878625768735613143059121717342809087505210132605395467902337545469985027613282947857556899874949540130616308185770337710611777673233429594118428877773602816 : Int) = (70022714671802352646494451102379834143326586724243468196207323375056746321734399786996217642161941439193320963484739180157460271057632194802997941646241000652515 : Int) * 52414111162344989281702192634376458184565960555247256167788707495654109660691634797400426752802839322886730783176074830692751814441186321 * 40452716238706248692103914465610667528098864110012055035951627485231406362275237571177077959718170449958193692391653251848882782888879384857235828948079797600256 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogP6) / ((1 : Rat) - (q11EdgeS001G013082P05LogY ^ 2))))) = N3.frac (70022714671802352646494451102379834143326586724243468196207323375056746321734399786996217642161941439193320963484739180157460271057632194802997941646241000652515) (444979878625768735613143059121717342809087505210132605395467902337545469985027613282947857556899874949540130616308185770337710611777673233429594118428877773602816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (444979878625768735613143059121717342809087505210132605395467902337545469985027613282947857556899874949540130616308185770337710611777673233429594118428877773602816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1286888947241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (444979878625768735613143059121717342809087505210132605395467902337545469985027613282947857556899874949540130616308185770337710611777673233429594118428877773602816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((70022714671802352646494451102379834143326586724243468196207323375056746321734399786996217642161941439193320963484739180157460271057632194802997941646241000652515 : Int) * 1286888947241 + (1 : Int) * 444979878625768735613143059121717342809087505210132605395467902337545469985027613282947857556899874949540130616308185770337710611777673233429594118428877773602816) * (444979878625768735613143059121717342809087505210132605395467902337545469985027613282947857556899874949540130616308185770337710611777673233429594118428877773602816 : Int) = (70022714672148132194589704005754244048339536187163182498988168891499964427076266482349564040670399042346828810490549806245546351171512421722323979299956289765091 : Int) * 444979878625768735613143059121717342809087505210132605395467902337545469985027613282947857556899874949540130616308185770337710611777673233429594118428877773602816 * 1286888947241 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogP6) / ((1 : Rat) - (q11EdgeS001G013082P05LogY ^ 2))))) + ((q11EdgeS001G013082P05LogUp - q11EdgeS001G013082P05LogDown) / q11EdgeS001G013082P05LogDown)) = N3.frac (70022714672148132194589704005754244048339536187163182498988168891499964427076266482349564040670399042346828810490549806245546351171512421722323979299956289765091) (444979878625768735613143059121717342809087505210132605395467902337545469985027613282947857556899874949540130616308185770337710611777673233429594118428877773602816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G013082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (444979878625768735613143059121717342809087505210132605395467902337545469985027613282947857556899874949540130616308185770337710611777673233429594118428877773602816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (212182940781483047300883798180445357708495857815805723855718566101811156265748793260072640207719743227739396389154522786301474862946354500498578128065527808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((70022714672148132194589704005754244048339536187163182498988168891499964427076266482349564040670399042346828810490549806245546351171512421722323979299956289765091 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 444979878625768735613143059121717342809087505210132605395467902337545469985027613282947857556899874949540130616308185770337710611777673233429594118428877773602816) * (212182940781483047300883798180445357708495857815805723855718566101811156265748793260072640207719743227739396389154522786301474862946354500498578128065527808000000000000000000000 : Int) = (180463439439538193911979458648470841961365176982676117783563098437433617543343116054995504541526566404739238101712220362962761033725383503580627529502081665546594739639955405119 : Int) * 444979878625768735613143059121717342809087505210132605395467902337545469985027613282947857556899874949540130616308185770337710611777673233429594118428877773602816 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogP6) / ((1 : Rat) - (q11EdgeS001G013082P05LogY ^ 2))))) + ((q11EdgeS001G013082P05LogUp - q11EdgeS001G013082P05LogDown) / q11EdgeS001G013082P05LogDown)) + ((q11EdgeS001G013082P05LogK : Rat) * L2.hi)) = N3.frac (180463439439538193911979458648470841961365176982676117783563098437433617543343116054995504541526566404739238101712220362962761033725383503580627529502081665546594739639955405119) (212182940781483047300883798180445357708495857815805723855718566101811156265748793260072640207719743227739396389154522786301474862946354500498578128065527808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (212182940781483047300883798180445357708495857815805723855718566101811156265748793260072640207719743227739396389154522786301474862946354500498578128065527808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (935144217161 : Int) * 212182940781483047300883798180445357708495857815805723855718566101811156265748793260072640207719743227739396389154522786301474862946354500498578128065527808000000000000000000000 ≤ (180463439439369631118033554197812250440212973901341828672381318859706485955591942090745816249260102323245204320128918773155042473548833866800751614455336548983867958692065658561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18114137152022491342375126904363706405352306647611903197941400227883747153998925043274351455364748756078560784156436064407303005158745306612255300722704938163440180274539790336 rfl
  have hInt114 : (180463439439369631118033554197812250440212973901341828672381318859706485955591942090745816249260102323245204320128918773155042473548833866800751614455336548983867958692065658561 : Int) * 1099511627776 < ((935144217161 : Int)+1) * 212182940781483047300883798180445357708495857815805723855718566101811156265748793260072640207719743227739396389154522786301474862946354500498578128065527808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194068803629460555958508671276081651303143551168193820657777165873927409111749868216798288752354994471660835604998086721894171857787609193886322827342822869836559819725460209663 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogP6) / ((1 : Rat) - (q11EdgeS001G013082P05LogY ^ 2))))) + ((q11EdgeS001G013082P05LogK : Rat) * L2.lo))) = N3.frac (935144217161) 1099511627776 := root129_rdn_cert (935144217161 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (212182940781483047300883798180445357708495857815805723855718566101811156265748793260072640207719743227739396389154522786301474862946354500498578128065527808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((935144217162 : Int)-1) * 212182940781483047300883798180445357708495857815805723855718566101811156265748793260072640207719743227739396389154522786301474862946354500498578128065527808000000000000000000000 < (180463439439538193911979458648470841961365176982676117783563098437433617543343116054995504541526566404739238101712220362962761033725383503580627529502081665546594739639955405119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203450889105954371974566165565894451411739449286882609737133766635524415841124529773783906034706549977067342333969721013012404084261671658956469543185285867326279650441212985343 rfl
  have hInt118 : (180463439439538193911979458648470841961365176982676117783563098437433617543343116054995504541526566404739238101712220362962761033725383503580627529502081665546594739639955405119 : Int) * 1099511627776 ≤ (935144217162 : Int) * 212182940781483047300883798180445357708495857815805723855718566101811156265748793260072640207719743227739396389154522786301474862946354500498578128065527808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8732051675528675326317632614550906296756408528923114118584799466286740424624263486288734173013193250672054055184801773289070778684682841542108584880241940673720349558787014656 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogP6) / ((1 : Rat) - (q11EdgeS001G013082P05LogY ^ 2))))) + ((q11EdgeS001G013082P05LogUp - q11EdgeS001G013082P05LogDown) / q11EdgeS001G013082P05LogDown)) + ((q11EdgeS001G013082P05LogK : Rat) * L2.hi))) = N3.frac (935144217162) 1099511627776 := root129_rup_cert (935144217162 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G013082P05LogPositive.lo = N3.frac (935144217161) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G013082P05LogPositive.hi = N3.frac (467572108581) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (935144217161 : Int) * 1099511627776 = (935144217161 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogP6) / ((1 : Rat) - (q11EdgeS001G013082P05LogY ^ 2))))) + ((q11EdgeS001G013082P05LogK : Rat) * L2.lo))) = q11EdgeS001G013082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (935144217162 : Int) * 549755813888 = (467572108581 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082P05LogY * q11EdgeS001G013082P05LogP6) / ((1 : Rat) - (q11EdgeS001G013082P05LogY ^ 2))))) + ((q11EdgeS001G013082P05LogUp - q11EdgeS001G013082P05LogDown) / q11EdgeS001G013082P05LogDown)) + ((q11EdgeS001G013082P05LogK : Rat) * L2.hi))) = q11EdgeS001G013082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G013082P05LogValue : QI := ⟨((935144217161 : Rat) / 1099511627776), ((467572108581 : Rat) / 549755813888)⟩
theorem q11EdgeS001G013082P05LogValue_exact : logI q11EdgeS001G013082P05LogArgument = q11EdgeS001G013082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G013082P05LogArgument q11EdgeS001G013082P05LogK q11EdgeS001G013082P05LogPositive q11EdgeS001G013082P05LogValue q11EdgeS001G013082P05LogK_exact q11EdgeS001G013082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P05LogArgument = N3.frac (3583886436401789118093562045565459127689) (1531027528793250408124951329468006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1531027528793250408124951329468006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1531027528793250408124951329468006249999 rfl
  have hInt7 : (0 : Int) * 1531027528793250408124951329468006250000 < (3583886436401789118093562045565459127689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3583886436401789118093562045565459127688 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G013082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082P05LogPositive.lo = N3.frac (935144217161) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G013082P05LogPositive.hi = N3.frac (467572108581) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G013082P05LogValue.lo = N3.frac (935144217161) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G013082P05LogValue.hi = N3.frac (467572108581) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (935144217161 : Int) * 1099511627776 = (935144217161 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G013082P05LogPositive.lo = q11EdgeS001G013082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (467572108581 : Int) * 549755813888 = (467572108581 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G013082P05LogPositive.hi = q11EdgeS001G013082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G013082P05AtanMagnitude : Rat := ((59752806288689821117 : Rat) / 3672679815625000000)
def q11EdgeS001G013082P05AtanReduced : Rat := ((3672679815625000000 : Rat) / 59752806288689821117)
def q11EdgeS001G013082P05AtanRatio : Rat := ((3672679815625000000 : Rat) / 59752806288689821117)
def q11EdgeS001G013082P05AtanDown : Rat := ((67580995993 : Rat) / 1099511627776)
def q11EdgeS001G013082P05AtanUp : Rat := ((33790497997 : Rat) / 549755813888)
def q11EdgeS001G013082P05AtanIndex : Nat := 0
theorem q11EdgeS001G013082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G013082P05AtanArgument = q11EdgeS001G013082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G013082P05AtanArgument = N3.frac (59752806288689821117) (3672679815625000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3672679815625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3672679815624999999 rfl
  have hInt5 : (0 : Int) * 3672679815625000000 ≤ (59752806288689821117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59752806288689821117 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G013082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G013082P05AtanMagnitude = N3.frac (59752806288689821117) (3672679815625000000) := rfl
  have hInt8 : (3672679815625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3672679815625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (59752806288689821117 : Int) * 3672679815625000000 = (59752806288689821117 : Int) * 3672679815625000000 := rfl
  have hBridge11 : q11EdgeS001G013082P05AtanArgument = q11EdgeS001G013082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G013082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G013082P05AtanMagnitude = q11EdgeS001G013082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G013082P05AtanMagnitude = N3.frac (59752806288689821117) (3672679815625000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3672679815625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3672679815624999999 rfl
  have hInt5 : (1 : Int) * 3672679815625000000 < (59752806288689821117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56080126473064821116 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G013082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3672679815625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59752806288689821117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (59752806288689821117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3672679815625000000 * (59752806288689821117 : Int) = (3672679815625000000 : Int) * 1 * (59752806288689821117 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G013082P05AtanMagnitude) = N3.frac (3672679815625000000) (59752806288689821117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G013082P05AtanReduced = N3.frac (3672679815625000000) (59752806288689821117) := rfl
  have hInt14 : (59752806288689821117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (59752806288689821117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3672679815625000000 : Int) * 59752806288689821117 = (3672679815625000000 : Int) * 59752806288689821117 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G013082P05AtanMagnitude) = q11EdgeS001G013082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G013082P05AtanIndex_exact : atIdx q11EdgeS001G013082P05AtanReduced = q11EdgeS001G013082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G013082P05AtanReduced = N3.frac (3672679815625000000) (59752806288689821117) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (59752806288689821117 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59752806288689821116 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3672679815625000000 : Int) * 8 < (1 : Int) * 59752806288689821117 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30371367763689821116 rfl
  have hBridge13 : q11EdgeS001G013082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G013082P05AtanIndex]
theorem q11EdgeS001G013082P05AtanRatio_exact : (q11EdgeS001G013082P05AtanReduced - (q11EdgeS001G013082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G013082P05AtanReduced * ((q11EdgeS001G013082P05AtanIndex : Rat) / 4)) = q11EdgeS001G013082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G013082P05AtanReduced = N3.frac (3672679815625000000) (59752806288689821117) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G013082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G013082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G013082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G013082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (59752806288689821117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59752806288689821117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3672679815625000000 : Int) * 1 - (0 : Int) * 59752806288689821117) * (59752806288689821117 : Int) = (3672679815625000000 : Int) * 59752806288689821117 * 1 := rfl
  have hBridge16 : (q11EdgeS001G013082P05AtanReduced - ((q11EdgeS001G013082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (3672679815625000000) (59752806288689821117) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (59752806288689821117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3672679815625000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 59752806288689821117 * 1 := rfl
  have hBridge22 : (q11EdgeS001G013082P05AtanReduced * ((q11EdgeS001G013082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G013082P05AtanReduced * ((q11EdgeS001G013082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59752806288689821117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59752806288689821117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3672679815625000000 : Int) * 1 * (59752806288689821117 : Int) = (3672679815625000000 : Int) * 59752806288689821117 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082P05AtanReduced - ((q11EdgeS001G013082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082P05AtanReduced * ((q11EdgeS001G013082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3672679815625000000) (59752806288689821117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G013082P05AtanRatio = N3.frac (3672679815625000000) (59752806288689821117) := rfl
  have hInt35 : (59752806288689821117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (59752806288689821117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3672679815625000000 : Int) * 59752806288689821117 = (3672679815625000000 : Int) * 59752806288689821117 := rfl
  have hBridge38 : ((q11EdgeS001G013082P05AtanReduced - ((q11EdgeS001G013082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082P05AtanReduced * ((q11EdgeS001G013082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G013082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G013082P05AtanDown_exact : rdn q11EdgeS001G013082P05AtanRatio = q11EdgeS001G013082P05AtanDown := by
  have hBridge1 : q11EdgeS001G013082P05AtanRatio = N3.frac (3672679815625000000) (59752806288689821117) := rfl
  have hInt2 : 0 < (59752806288689821117 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (67580995993 : Int) * 59752806288689821117 ≤ (3672679815625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11451306672136215819 rfl
  have hInt4 : (3672679815625000000 : Int) * 1099511627776 < ((67580995993 : Int)+1) * 59752806288689821117 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48301499616553605297 rfl
  have hBridge5 : (rdn q11EdgeS001G013082P05AtanRatio) = N3.frac (67580995993) 1099511627776 := root129_rdn_cert (67580995993 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082P05AtanDown = N3.frac (67580995993) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67580995993 : Int) * 1099511627776 = (67580995993 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G013082P05AtanRatio) = q11EdgeS001G013082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G013082P05AtanUp_exact : rup q11EdgeS001G013082P05AtanRatio = q11EdgeS001G013082P05AtanUp := by
  have hBridge1 : q11EdgeS001G013082P05AtanRatio = N3.frac (3672679815625000000) (59752806288689821117) := rfl
  have hInt2 : 0 < (59752806288689821117 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((67580995994 : Int)-1) * 59752806288689821117 < (3672679815625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11451306672136215818 rfl
  have hInt4 : (3672679815625000000 : Int) * 1099511627776 ≤ (67580995994 : Int) * 59752806288689821117 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48301499616553605298 rfl
  have hBridge5 : (rup q11EdgeS001G013082P05AtanRatio) = N3.frac (67580995994) 1099511627776 := root129_rup_cert (67580995994 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082P05AtanUp = N3.frac (33790497997) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67580995994 : Int) * 549755813888 = (33790497997 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G013082P05AtanRatio) = q11EdgeS001G013082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G013082P05AtanH0 : Rat := ((1276607677455195852610246715939637279403774013234744140692298392558269785334866703443805239991408847232239806119654124101219 : Rat) / (495 * 2 ^ 400))
def q11EdgeS001G013082P05AtanH1 : Rat := ((351641127117300991033393934604200785243012703510188756715596326004024810052741922269880936354701549 : Rat) / (495 * 2 ^ 320))
def q11EdgeS001G013082P05AtanH2 : Rat := ((174447227248405036005133452226563030803944563183060591173706602948484043459 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G013082P05AtanH3 : Rat := ((144264828801210945744506859046378532294436642335839 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G013082P05AtanH4 : Rat := ((13257079296586267983263495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G013082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082P05AtanP1 : Rat := ((4567191019405882056049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G013082P05AtanP2 : Rat := ((20859233807741740123485235091284563577490401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G013082P05AtanP3 : Rat := ((95268105318405636868906745342935730314993372871276081893441485649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G013082P05AtanP4 : Rat := ((435107635046035974569173319373719291067479383440125252886037302991357117454689247140801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G013082P05AtanP5 : Rat := ((1987219683257187536118343788623424994632078073890040591366810281048578953083027673886657012892099204476755249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G013082P05AtanP6 : Rat := ((9076011890958828393019907690972230834014854180603016419355926269049964493244135118630647912897244918123191092394611416692272951201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G013082P05AtanH6_exact : hsum (-q11EdgeS001G013082P05AtanDown ^ 2) 6 0 = q11EdgeS001G013082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G013082P05AtanDown = N3.frac (67580995993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67580995993 : Int) * (67580995993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567191019405882056049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P05AtanDown ^ 2) = (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) := pow_two q11EdgeS001G013082P05AtanDown
  have hBridge8 : (q11EdgeS001G013082P05AtanDown ^ 2) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P05AtanDown ^ 2)) = N3.frac (-4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G013082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G013082P05AtanH5_exact : hsum (-q11EdgeS001G013082P05AtanDown ^ 2) 5 1 = q11EdgeS001G013082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G013082P05AtanDown = N3.frac (67580995993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67580995993 : Int) * (67580995993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567191019405882056049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P05AtanDown ^ 2) = (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) := pow_two q11EdgeS001G013082P05AtanDown
  have hBridge8 : (q11EdgeS001G013082P05AtanDown ^ 2) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P05AtanDown ^ 2)) = N3.frac (-4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4567191019405882056049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P05AtanDown ^ 2)) * q11EdgeS001G013082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082P05AtanDown ^ 2)) * q11EdgeS001G013082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082P05AtanDown ^ 2)) * q11EdgeS001G013082P05AtanH6)) = q11EdgeS001G013082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P05AtanDown ^ 2) 5 0 q11EdgeS001G013082P05AtanH6 q11EdgeS001G013082P05AtanH5 q11EdgeS001G013082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_273b9d46218ada88 : q11EdgeS001G013082P05AtanH4 = N3.frac (13257079296586267983263495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G013082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P05AtanH4_exact : hsum (-q11EdgeS001G013082P05AtanDown ^ 2) 4 2 = q11EdgeS001G013082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G013082P05AtanDown = N3.frac (67580995993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67580995993 : Int) * (67580995993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567191019405882056049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P05AtanDown ^ 2) = (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) := pow_two q11EdgeS001G013082P05AtanDown
  have hBridge8 : (q11EdgeS001G013082P05AtanDown ^ 2) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P05AtanDown ^ 2)) = N3.frac (-4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P05AtanH4 = N3.frac (13257079296586267983263495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_273b9d46218ada88
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4567191019405882056049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4567191019405882056049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P05AtanDown ^ 2)) * q11EdgeS001G013082P05AtanH5) = N3.frac (-4567191019405882056049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4567191019405882056049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13257079296586267983263495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082P05AtanDown ^ 2)) * q11EdgeS001G013082P05AtanH5)) = N3.frac (13257079296586267983263495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13257079296586267983263495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13257079296586267983263495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082P05AtanDown ^ 2)) * q11EdgeS001G013082P05AtanH5)) = q11EdgeS001G013082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P05AtanDown ^ 2) 4 1 q11EdgeS001G013082P05AtanH5 q11EdgeS001G013082P05AtanH4 q11EdgeS001G013082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_38d3aaddf249addb : q11EdgeS001G013082P05AtanH3 = N3.frac (144264828801210945744506859046378532294436642335839) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G013082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P05AtanH3_exact : hsum (-q11EdgeS001G013082P05AtanDown ^ 2) 3 3 = q11EdgeS001G013082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G013082P05AtanDown = N3.frac (67580995993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67580995993 : Int) * (67580995993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567191019405882056049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P05AtanDown ^ 2) = (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) := pow_two q11EdgeS001G013082P05AtanDown
  have hBridge8 : (q11EdgeS001G013082P05AtanDown ^ 2) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P05AtanDown ^ 2)) = N3.frac (-4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P05AtanH3 = N3.frac (144264828801210945744506859046378532294436642335839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_38d3aaddf249addb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P05AtanH4 = N3.frac (13257079296586267983263495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_273b9d46218ada88
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4567191019405882056049 : Int) * (13257079296586267983263495 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-60547613506920451093991341790498093071525631255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P05AtanDown ^ 2)) * q11EdgeS001G013082P05AtanH4) = N3.frac (-60547613506920451093991341790498093071525631255) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-60547613506920451093991341790498093071525631255 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144264828801210945744506859046378532294436642335839 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082P05AtanDown ^ 2)) * q11EdgeS001G013082P05AtanH4)) = N3.frac (144264828801210945744506859046378532294436642335839) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144264828801210945744506859046378532294436642335839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144264828801210945744506859046378532294436642335839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082P05AtanDown ^ 2)) * q11EdgeS001G013082P05AtanH4)) = q11EdgeS001G013082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P05AtanDown ^ 2) 3 2 q11EdgeS001G013082P05AtanH4 q11EdgeS001G013082P05AtanH3 q11EdgeS001G013082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4b88d0a5724606ad : q11EdgeS001G013082P05AtanH2 = N3.frac (174447227248405036005133452226563030803944563183060591173706602948484043459) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G013082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P05AtanH2_exact : hsum (-q11EdgeS001G013082P05AtanDown ^ 2) 2 4 = q11EdgeS001G013082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G013082P05AtanDown = N3.frac (67580995993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67580995993 : Int) * (67580995993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567191019405882056049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P05AtanDown ^ 2) = (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) := pow_two q11EdgeS001G013082P05AtanDown
  have hBridge8 : (q11EdgeS001G013082P05AtanDown ^ 2) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P05AtanDown ^ 2)) = N3.frac (-4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P05AtanH2 = N3.frac (174447227248405036005133452226563030803944563183060591173706602948484043459) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4b88d0a5724606ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P05AtanH3 = N3.frac (144264828801210945744506859046378532294436642335839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_38d3aaddf249addb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4567191019405882056049 : Int) * (144264828801210945744506859046378532294436642335839 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-94126432931002524722600069397180452595268521525137136066482195897062873 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P05AtanDown ^ 2)) * q11EdgeS001G013082P05AtanH3) = N3.frac (-94126432931002524722600069397180452595268521525137136066482195897062873) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-94126432931002524722600069397180452595268521525137136066482195897062873 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174447227248405036005133452226563030803944563183060591173706602948484043459 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082P05AtanDown ^ 2)) * q11EdgeS001G013082P05AtanH3)) = N3.frac (174447227248405036005133452226563030803944563183060591173706602948484043459) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174447227248405036005133452226563030803944563183060591173706602948484043459 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174447227248405036005133452226563030803944563183060591173706602948484043459 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082P05AtanDown ^ 2)) * q11EdgeS001G013082P05AtanH3)) = q11EdgeS001G013082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P05AtanDown ^ 2) 2 3 q11EdgeS001G013082P05AtanH3 q11EdgeS001G013082P05AtanH2 q11EdgeS001G013082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d075f59ca32227b5 : q11EdgeS001G013082P05AtanH1 = N3.frac (351641127117300991033393934604200785243012703510188756715596326004024810052741922269880936354701549) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G013082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P05AtanH1_exact : hsum (-q11EdgeS001G013082P05AtanDown ^ 2) 1 5 = q11EdgeS001G013082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G013082P05AtanDown = N3.frac (67580995993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67580995993 : Int) * (67580995993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567191019405882056049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P05AtanDown ^ 2) = (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) := pow_two q11EdgeS001G013082P05AtanDown
  have hBridge8 : (q11EdgeS001G013082P05AtanDown ^ 2) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P05AtanDown ^ 2)) = N3.frac (-4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P05AtanH1 = N3.frac (351641127117300991033393934604200785243012703510188756715596326004024810052741922269880936354701549) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d075f59ca32227b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P05AtanH2 = N3.frac (174447227248405036005133452226563030803944563183060591173706602948484043459) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4b88d0a5724606ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4567191019405882056049 : Int) * (174447227248405036005133452226563030803944563183060591173706602948484043459 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-796733809649172561784646913775313666433542678658950325665539286641444701063768483907807989833491 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P05AtanDown ^ 2)) * q11EdgeS001G013082P05AtanH2) = N3.frac (-796733809649172561784646913775313666433542678658950325665539286641444701063768483907807989833491) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-796733809649172561784646913775313666433542678658950325665539286641444701063768483907807989833491 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351641127117300991033393934604200785243012703510188756715596326004024810052741922269880936354701549 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082P05AtanDown ^ 2)) * q11EdgeS001G013082P05AtanH2)) = N3.frac (351641127117300991033393934604200785243012703510188756715596326004024810052741922269880936354701549) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351641127117300991033393934604200785243012703510188756715596326004024810052741922269880936354701549 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351641127117300991033393934604200785243012703510188756715596326004024810052741922269880936354701549 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082P05AtanDown ^ 2)) * q11EdgeS001G013082P05AtanH2)) = q11EdgeS001G013082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P05AtanDown ^ 2) 1 4 q11EdgeS001G013082P05AtanH2 q11EdgeS001G013082P05AtanH1 q11EdgeS001G013082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_29caeaa347e43391 : q11EdgeS001G013082P05AtanH0 = N3.frac (1276607677455195852610246715939637279403774013234744140692298392558269785334866703443805239991408847232239806119654124101219) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G013082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P05AtanH0_exact : hsum (-q11EdgeS001G013082P05AtanDown ^ 2) 0 6 = q11EdgeS001G013082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G013082P05AtanDown = N3.frac (67580995993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67580995993 : Int) * (67580995993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567191019405882056049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P05AtanDown ^ 2) = (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) := pow_two q11EdgeS001G013082P05AtanDown
  have hBridge8 : (q11EdgeS001G013082P05AtanDown ^ 2) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P05AtanDown ^ 2)) = N3.frac (-4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P05AtanH0 = N3.frac (1276607677455195852610246715939637279403774013234744140692298392558269785334866703443805239991408847232239806119654124101219) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_29caeaa347e43391
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P05AtanH1 = N3.frac (351641127117300991033393934604200785243012703510188756715596326004024810052741922269880936354701549) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d075f59ca32227b5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4567191019405882056049 : Int) * (351641127117300991033393934604200785243012703510188756715596326004024810052741922269880936354701549 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1606012197823899269433274201853598389430354215721498158877988929350787563469687897869209882259379328532264006855885119901 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P05AtanDown ^ 2)) * q11EdgeS001G013082P05AtanH1) = N3.frac (-1606012197823899269433274201853598389430354215721498158877988929350787563469687897869209882259379328532264006855885119901) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1606012197823899269433274201853598389430354215721498158877988929350787563469687897869209882259379328532264006855885119901 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276607677455195852610246715939637279403774013234744140692298392558269785334866703443805239991408847232239806119654124101219 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082P05AtanDown ^ 2)) * q11EdgeS001G013082P05AtanH1)) = N3.frac (1276607677455195852610246715939637279403774013234744140692298392558269785334866703443805239991408847232239806119654124101219) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276607677455195852610246715939637279403774013234744140692298392558269785334866703443805239991408847232239806119654124101219 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276607677455195852610246715939637279403774013234744140692298392558269785334866703443805239991408847232239806119654124101219 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082P05AtanDown ^ 2)) * q11EdgeS001G013082P05AtanH1)) = q11EdgeS001G013082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P05AtanDown ^ 2) 0 5 q11EdgeS001G013082P05AtanH1 q11EdgeS001G013082P05AtanH0 q11EdgeS001G013082P05AtanH1_exact hBridge33
theorem q11EdgeS001G013082P05AtanP0_exact : (q11EdgeS001G013082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G013082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G013082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ce81e0bb1eb49643 : q11EdgeS001G013082P05AtanP1 = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G013082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P05AtanP1_exact : (q11EdgeS001G013082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G013082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G013082P05AtanP1 = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ce81e0bb1eb49643
  have hBridge2 : q11EdgeS001G013082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082P05AtanDown = N3.frac (67580995993) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67580995993 : Int) * (67580995993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567191019405882056049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P05AtanDown ^ 2) = (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) := pow_two q11EdgeS001G013082P05AtanDown
  have hBridge10 : (q11EdgeS001G013082P05AtanDown ^ 2) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4567191019405882056049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567191019405882056049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P05AtanP0 * (q11EdgeS001G013082P05AtanDown ^ 2)) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4567191019405882056049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4567191019405882056049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P05AtanP0 * (q11EdgeS001G013082P05AtanDown ^ 2)) = q11EdgeS001G013082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P05AtanDown ^ 2) 0 q11EdgeS001G013082P05AtanP0 q11EdgeS001G013082P05AtanP1 q11EdgeS001G013082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b9cf8fb336f68765 : q11EdgeS001G013082P05AtanP2 = N3.frac (20859233807741740123485235091284563577490401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G013082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P05AtanP2_exact : (q11EdgeS001G013082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G013082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G013082P05AtanP2 = N3.frac (20859233807741740123485235091284563577490401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b9cf8fb336f68765
  have hBridge2 : q11EdgeS001G013082P05AtanP1 = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ce81e0bb1eb49643
  have hBridge3 : q11EdgeS001G013082P05AtanDown = N3.frac (67580995993) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67580995993 : Int) * (67580995993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567191019405882056049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P05AtanDown ^ 2) = (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) := pow_two q11EdgeS001G013082P05AtanDown
  have hBridge10 : (q11EdgeS001G013082P05AtanDown ^ 2) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4567191019405882056049 : Int) * (4567191019405882056049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (20859233807741740123485235091284563577490401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P05AtanP1 * (q11EdgeS001G013082P05AtanDown ^ 2)) = N3.frac (20859233807741740123485235091284563577490401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20859233807741740123485235091284563577490401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (20859233807741740123485235091284563577490401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P05AtanP1 * (q11EdgeS001G013082P05AtanDown ^ 2)) = q11EdgeS001G013082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P05AtanDown ^ 2) 1 q11EdgeS001G013082P05AtanP1 q11EdgeS001G013082P05AtanP2 q11EdgeS001G013082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bf7b3c377920275e : q11EdgeS001G013082P05AtanP3 = N3.frac (95268105318405636868906745342935730314993372871276081893441485649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G013082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P05AtanP3_exact : (q11EdgeS001G013082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G013082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G013082P05AtanP3 = N3.frac (95268105318405636868906745342935730314993372871276081893441485649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bf7b3c377920275e
  have hBridge2 : q11EdgeS001G013082P05AtanP2 = N3.frac (20859233807741740123485235091284563577490401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b9cf8fb336f68765
  have hBridge3 : q11EdgeS001G013082P05AtanDown = N3.frac (67580995993) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67580995993 : Int) * (67580995993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567191019405882056049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P05AtanDown ^ 2) = (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) := pow_two q11EdgeS001G013082P05AtanDown
  have hBridge10 : (q11EdgeS001G013082P05AtanDown ^ 2) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20859233807741740123485235091284563577490401 : Int) * (4567191019405882056049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (95268105318405636868906745342935730314993372871276081893441485649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P05AtanP2 * (q11EdgeS001G013082P05AtanDown ^ 2)) = N3.frac (95268105318405636868906745342935730314993372871276081893441485649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95268105318405636868906745342935730314993372871276081893441485649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (95268105318405636868906745342935730314993372871276081893441485649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P05AtanP2 * (q11EdgeS001G013082P05AtanDown ^ 2)) = q11EdgeS001G013082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P05AtanDown ^ 2) 2 q11EdgeS001G013082P05AtanP2 q11EdgeS001G013082P05AtanP3 q11EdgeS001G013082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f2faae264a2c48a6 : q11EdgeS001G013082P05AtanP4 = N3.frac (435107635046035974569173319373719291067479383440125252886037302991357117454689247140801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G013082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P05AtanP4_exact : (q11EdgeS001G013082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G013082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G013082P05AtanP4 = N3.frac (435107635046035974569173319373719291067479383440125252886037302991357117454689247140801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f2faae264a2c48a6
  have hBridge2 : q11EdgeS001G013082P05AtanP3 = N3.frac (95268105318405636868906745342935730314993372871276081893441485649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bf7b3c377920275e
  have hBridge3 : q11EdgeS001G013082P05AtanDown = N3.frac (67580995993) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67580995993 : Int) * (67580995993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567191019405882056049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P05AtanDown ^ 2) = (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) := pow_two q11EdgeS001G013082P05AtanDown
  have hBridge10 : (q11EdgeS001G013082P05AtanDown ^ 2) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95268105318405636868906745342935730314993372871276081893441485649 : Int) * (4567191019405882056049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (435107635046035974569173319373719291067479383440125252886037302991357117454689247140801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P05AtanP3 * (q11EdgeS001G013082P05AtanDown ^ 2)) = N3.frac (435107635046035974569173319373719291067479383440125252886037302991357117454689247140801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (435107635046035974569173319373719291067479383440125252886037302991357117454689247140801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (435107635046035974569173319373719291067479383440125252886037302991357117454689247140801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P05AtanP3 * (q11EdgeS001G013082P05AtanDown ^ 2)) = q11EdgeS001G013082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P05AtanDown ^ 2) 3 q11EdgeS001G013082P05AtanP3 q11EdgeS001G013082P05AtanP4 q11EdgeS001G013082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_81d8754a32ac610c : q11EdgeS001G013082P05AtanP5 = N3.frac (1987219683257187536118343788623424994632078073890040591366810281048578953083027673886657012892099204476755249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G013082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P05AtanP5_exact : (q11EdgeS001G013082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G013082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G013082P05AtanP5 = N3.frac (1987219683257187536118343788623424994632078073890040591366810281048578953083027673886657012892099204476755249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_81d8754a32ac610c
  have hBridge2 : q11EdgeS001G013082P05AtanP4 = N3.frac (435107635046035974569173319373719291067479383440125252886037302991357117454689247140801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f2faae264a2c48a6
  have hBridge3 : q11EdgeS001G013082P05AtanDown = N3.frac (67580995993) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67580995993 : Int) * (67580995993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567191019405882056049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P05AtanDown ^ 2) = (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) := pow_two q11EdgeS001G013082P05AtanDown
  have hBridge10 : (q11EdgeS001G013082P05AtanDown ^ 2) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (435107635046035974569173319373719291067479383440125252886037302991357117454689247140801 : Int) * (4567191019405882056049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1987219683257187536118343788623424994632078073890040591366810281048578953083027673886657012892099204476755249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P05AtanP4 * (q11EdgeS001G013082P05AtanDown ^ 2)) = N3.frac (1987219683257187536118343788623424994632078073890040591366810281048578953083027673886657012892099204476755249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1987219683257187536118343788623424994632078073890040591366810281048578953083027673886657012892099204476755249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1987219683257187536118343788623424994632078073890040591366810281048578953083027673886657012892099204476755249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P05AtanP4 * (q11EdgeS001G013082P05AtanDown ^ 2)) = q11EdgeS001G013082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P05AtanDown ^ 2) 4 q11EdgeS001G013082P05AtanP4 q11EdgeS001G013082P05AtanP5 q11EdgeS001G013082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5b41c53dadce0325 : q11EdgeS001G013082P05AtanP6 = N3.frac (9076011890958828393019907690972230834014854180603016419355926269049964493244135118630647912897244918123191092394611416692272951201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G013082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P05AtanP6_exact : (q11EdgeS001G013082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G013082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G013082P05AtanP6 = N3.frac (9076011890958828393019907690972230834014854180603016419355926269049964493244135118630647912897244918123191092394611416692272951201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5b41c53dadce0325
  have hBridge2 : q11EdgeS001G013082P05AtanP5 = N3.frac (1987219683257187536118343788623424994632078073890040591366810281048578953083027673886657012892099204476755249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_81d8754a32ac610c
  have hBridge3 : q11EdgeS001G013082P05AtanDown = N3.frac (67580995993) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67580995993 : Int) * (67580995993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567191019405882056049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P05AtanDown ^ 2) = (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanDown) := pow_two q11EdgeS001G013082P05AtanDown
  have hBridge10 : (q11EdgeS001G013082P05AtanDown ^ 2) = N3.frac (4567191019405882056049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1987219683257187536118343788623424994632078073890040591366810281048578953083027673886657012892099204476755249 : Int) * (4567191019405882056049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9076011890958828393019907690972230834014854180603016419355926269049964493244135118630647912897244918123191092394611416692272951201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P05AtanP5 * (q11EdgeS001G013082P05AtanDown ^ 2)) = N3.frac (9076011890958828393019907690972230834014854180603016419355926269049964493244135118630647912897244918123191092394611416692272951201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9076011890958828393019907690972230834014854180603016419355926269049964493244135118630647912897244918123191092394611416692272951201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9076011890958828393019907690972230834014854180603016419355926269049964493244135118630647912897244918123191092394611416692272951201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P05AtanP5 * (q11EdgeS001G013082P05AtanDown ^ 2)) = q11EdgeS001G013082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P05AtanDown ^ 2) 5 q11EdgeS001G013082P05AtanP5 q11EdgeS001G013082P05AtanP6 q11EdgeS001G013082P05AtanP5_exact hBridge19
def q11EdgeS001G013082P05AtanSeries : QI := ⟨((1355891834662196115077636818765995873564665747693516732119227483800724477923721499866461681687511932250998959874129642458632998633737091010678928914229939605961 : Rat) / (6435 * 2 ^ 520)), ((1355891834682285174231184231730781662824865497366981086317895970150136603562910988180166304829915414723324816726039742859159642790660955744001261915470799105591 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G013082P05AtanShifted : QI := ⟨((1355891834662196115077636818765995873564665747693516732119227483800724477923721499866461681687511932250998959874129642458632998633737091010678928914229939605961 : Rat) / (6435 * 2 ^ 520)), ((1355891834682285174231184231730781662824865497366981086317895970150136603562910988180166304829915414723324816726039742859159642790660955744001261915470799105591 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G013082P05AtanPositive : QI := ⟨((635891929299071023311111084794209095774945697624876759718246788620757255079333169892436577301963160083393812664285305195478405540369343693673225442761518867936410718456124901 : Rat) / (122737884521484375 * 2 ^ 520)), ((635891929299454191708327592616668068191822892578388689565611033591850767641375843369864098990525806457349492273031857673386042155482302850415217114956692150692544459455982107 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G013082P05AtanValue : QI := ⟨((1659612742359 : Rat) / 1099511627776), ((1659612742361 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0c648dbec3c49705 : q11EdgeS001G013082P05AtanSeries.lo = N3.frac (1355891834662196115077636818765995873564665747693516732119227483800724477923721499866461681687511932250998959874129642458632998633737091010678928914229939605961) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_13330280cb157f7b : q11EdgeS001G013082P05AtanSeries.hi = N3.frac (1355891834682285174231184231730781662824865497366981086317895970150136603562910988180166304829915414723324816726039742859159642790660955744001261915470799105591) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P05AtanSeries_exact : atser q11EdgeS001G013082P05AtanRatio = q11EdgeS001G013082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G013082P05AtanRatio q11EdgeS001G013082P05AtanDown q11EdgeS001G013082P05AtanUp q11EdgeS001G013082P05AtanH0 q11EdgeS001G013082P05AtanP6 q11EdgeS001G013082P05AtanSeries
    q11EdgeS001G013082P05AtanDown_exact q11EdgeS001G013082P05AtanUp_exact q11EdgeS001G013082P05AtanH0_exact q11EdgeS001G013082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P05AtanDown = N3.frac (67580995993) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G013082P05AtanUp = N3.frac (33790497997) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G013082P05AtanH0 = N3.frac (1276607677455195852610246715939637279403774013234744140692298392558269785334866703443805239991408847232239806119654124101219) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_29caeaa347e43391
  have hBridge7 : q11EdgeS001G013082P05AtanP6 = N3.frac (9076011890958828393019907690972230834014854180603016419355926269049964493244135118630647912897244918123191092394611416692272951201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5b41c53dadce0325
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (67580995993 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67580995993 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G013082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (67580995993 : Int) * (1276607677455195852610246715939637279403774013234744140692298392558269785334866703443805239991408847232239806119654124101219 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (86274418334732627352283301900658036209259873017494772740506445913440771381728596848624921224531804659226747477787442239430405965415467 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanH0) = N3.frac (86274418334732627352283301900658036209259873017494772740506445913440771381728596848624921224531804659226747477787442239430405965415467) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (67580995993 : Int) * (9076011890958828393019907690972230834014854180603016419355926269049964493244135118630647912897244918123191092394611416692272951201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (613365923235308934556653010832824214267828908481811750960206060829469090334724171022928396248502521832422990295493526926272551629177065537593 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanP6) = N3.frac (613365923235308934556653010832824214267828908481811750960206060829469090334724171022928396248502521832422990295493526926272551629177065537593) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (613365923235308934556653010832824214267828908481811750960206060829469090334724171022928396248502521832422990295493526926272551629177065537593 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (613365923235308934556653010832824214267828908481811750960206060829469090334724171022928396248502521832422990295493526926272551629177065537593 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanP6) / (13 : Rat)) = N3.frac (613365923235308934556653010832824214267828908481811750960206060829469090334724171022928396248502521832422990295493526926272551629177065537593) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((86274418334732627352283301900658036209259873017494772740506445913440771381728596848624921224531804659226747477787442239430405965415467 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (613365923235308934556653010832824214267828908481811750960206060829469090334724171022928396248502521832422990295493526926272551629177065537593 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1355891834662196115077636818765995873564665747693516732119227483800724477923721499866461681687511932250998959874129642458632998633737091010678928914229939605961 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanH0) - ((q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanP6) / (13 : Rat))) = N3.frac (1355891834662196115077636818765995873564665747693516732119227483800724477923721499866461681687511932250998959874129642458632998633737091010678928914229939605961) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((86274418334732627352283301900658036209259873017494772740506445913440771381728596848624921224531804659226747477787442239430405965415467 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (613365923235308934556653010832824214267828908481811750960206060829469090334724171022928396248502521832422990295493526926272551629177065537593 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1355891834662196722309900821721841084651146472189488857269846880794357928527721721040861113064441244950111245891626256557393391172328748020505041799524821823031 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanH0) + ((q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanP6) / (13 : Rat))) = N3.frac (1355891834662196722309900821721841084651146472189488857269846880794357928527721721040861113064441244950111245891626256557393391172328748020505041799524821823031) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33790497997 : Int) * 1099511627776 - (67580995993 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G013082P05AtanUp - q11EdgeS001G013082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1355891834662196722309900821721841084651146472189488857269846880794357928527721721040861113064441244950111245891626256557393391172328748020505041799524821823031 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1355891834682285174231184231730781662824865497366981086317895970150136603562910988180166304829915414723324816726039742859159642790660955744001261915470799105591 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanH0) + ((q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G013082P05AtanUp - q11EdgeS001G013082P05AtanDown)) = N3.frac (1355891834682285174231184231730781662824865497366981086317895970150136603562910988180166304829915414723324816726039742859159642790660955744001261915470799105591) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G013082P05AtanSeries.lo = N3.frac (1355891834662196115077636818765995873564665747693516732119227483800724477923721499866461681687511932250998959874129642458632998633737091010678928914229939605961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c648dbec3c49705
  have hBridge52 : q11EdgeS001G013082P05AtanSeries.hi = N3.frac (1355891834682285174231184231730781662824865497366981086317895970150136603562910988180166304829915414723324816726039742859159642790660955744001261915470799105591) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13330280cb157f7b
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1355891834662196115077636818765995873564665747693516732119227483800724477923721499866461681687511932250998959874129642458632998633737091010678928914229939605961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1355891834662196115077636818765995873564665747693516732119227483800724477923721499866461681687511932250998959874129642458632998633737091010678928914229939605961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanH0) - ((q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanP6) / (13 : Rat))) = q11EdgeS001G013082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1355891834682285174231184231730781662824865497366981086317895970150136603562910988180166304829915414723324816726039742859159642790660955744001261915470799105591 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1355891834682285174231184231730781662824865497366981086317895970150136603562910988180166304829915414723324816726039742859159642790660955744001261915470799105591 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanH0) + ((q11EdgeS001G013082P05AtanDown * q11EdgeS001G013082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G013082P05AtanUp - q11EdgeS001G013082P05AtanDown)) = q11EdgeS001G013082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_de10fc5a0748439f : q11EdgeS001G013082P05AtanShifted.lo = N3.frac (1355891834662196115077636818765995873564665747693516732119227483800724477923721499866461681687511932250998959874129642458632998633737091010678928914229939605961) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73450633ab6e4f8b : q11EdgeS001G013082P05AtanShifted.hi = N3.frac (1355891834682285174231184231730781662824865497366981086317895970150136603562910988180166304829915414723324816726039742859159642790660955744001261915470799105591) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P05AtanShifted_exact : atanS q11EdgeS001G013082P05AtanReduced = q11EdgeS001G013082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G013082P05AtanReduced q11EdgeS001G013082P05AtanRatio q11EdgeS001G013082P05AtanIndex q11EdgeS001G013082P05AtanSeries q11EdgeS001G013082P05AtanShifted
    q11EdgeS001G013082P05AtanIndex_exact q11EdgeS001G013082P05AtanRatio_exact q11EdgeS001G013082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P05AtanSeries.lo = N3.frac (1355891834662196115077636818765995873564665747693516732119227483800724477923721499866461681687511932250998959874129642458632998633737091010678928914229939605961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c648dbec3c49705
  have hBridge5 : q11EdgeS001G013082P05AtanSeries.hi = N3.frac (1355891834682285174231184231730781662824865497366981086317895970150136603562910988180166304829915414723324816726039742859159642790660955744001261915470799105591) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13330280cb157f7b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1355891834662196115077636818765995873564665747693516732119227483800724477923721499866461681687511932250998959874129642458632998633737091010678928914229939605961 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1355891834662196115077636818765995873564665747693516732119227483800724477923721499866461681687511932250998959874129642458632998633737091010678928914229939605961 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G013082P05AtanSeries.lo) = N3.frac (1355891834662196115077636818765995873564665747693516732119227483800724477923721499866461681687511932250998959874129642458632998633737091010678928914229939605961) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1355891834682285174231184231730781662824865497366981086317895970150136603562910988180166304829915414723324816726039742859159642790660955744001261915470799105591 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1355891834682285174231184231730781662824865497366981086317895970150136603562910988180166304829915414723324816726039742859159642790660955744001261915470799105591 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G013082P05AtanSeries.hi) = N3.frac (1355891834682285174231184231730781662824865497366981086317895970150136603562910988180166304829915414723324816726039742859159642790660955744001261915470799105591) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G013082P05AtanShifted.lo = N3.frac (1355891834662196115077636818765995873564665747693516732119227483800724477923721499866461681687511932250998959874129642458632998633737091010678928914229939605961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de10fc5a0748439f
  have hBridge17 : q11EdgeS001G013082P05AtanShifted.hi = N3.frac (1355891834682285174231184231730781662824865497366981086317895970150136603562910988180166304829915414723324816726039742859159642790660955744001261915470799105591) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73450633ab6e4f8b
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1355891834662196115077636818765995873564665747693516732119227483800724477923721499866461681687511932250998959874129642458632998633737091010678928914229939605961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1355891834662196115077636818765995873564665747693516732119227483800724477923721499866461681687511932250998959874129642458632998633737091010678928914229939605961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G013082P05AtanSeries.lo) = q11EdgeS001G013082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1355891834682285174231184231730781662824865497366981086317895970150136603562910988180166304829915414723324816726039742859159642790660955744001261915470799105591 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1355891834682285174231184231730781662824865497366981086317895970150136603562910988180166304829915414723324816726039742859159642790660955744001261915470799105591 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G013082P05AtanSeries.hi) = q11EdgeS001G013082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G013082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_607f6dcb4d057a1b : q11EdgeS001G013082P05AtanPositive.lo = N3.frac (635891929299071023311111084794209095774945697624876759718246788620757255079333169892436577301963160083393812664285305195478405540369343693673225442761518867936410718456124901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c239d75f7ce9e9e2 : q11EdgeS001G013082P05AtanPositive.hi = N3.frac (635891929299454191708327592616668068191822892578388689565611033591850767641375843369864098990525806457349492273031857673386042155482302850415217114956692150692544459455982107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P05AtanPositive_exact : atanP q11EdgeS001G013082P05AtanMagnitude = q11EdgeS001G013082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G013082P05AtanMagnitude q11EdgeS001G013082P05AtanReduced q11EdgeS001G013082P05AtanShifted q11EdgeS001G013082P05AtanPositive
    q11EdgeS001G013082P05AtanReduced_exact q11EdgeS001G013082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P05AtanMagnitude = N3.frac (59752806288689821117) (3672679815625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3672679815625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3672679815624999999 rfl
  have hInt7 : (1 : Int) * 3672679815625000000 < (59752806288689821117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56080126473064821116 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G013082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G013082P05AtanShifted.lo = N3.frac (1355891834662196115077636818765995873564665747693516732119227483800724477923721499866461681687511932250998959874129642458632998633737091010678928914229939605961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de10fc5a0748439f
  have hBridge24 : q11EdgeS001G013082P05AtanShifted.hi = N3.frac (1355891834682285174231184231730781662824865497366981086317895970150136603562910988180166304829915414723324816726039742859159642790660955744001261915470799105591) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73450633ab6e4f8b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1355891834682285174231184231730781662824865497366981086317895970150136603562910988180166304829915414723324816726039742859159642790660955744001261915470799105591 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (635891929299071023311111084794209095774945697624876759718246788620757255079333169892436577301963160083393812664285305195478405540369343693673225442761518867936410718456124901 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082P05AtanShifted.hi) = N3.frac (635891929299071023311111084794209095774945697624876759718246788620757255079333169892436577301963160083393812664285305195478405540369343693673225442761518867936410718456124901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1355891834662196115077636818765995873564665747693516732119227483800724477923721499866461681687511932250998959874129642458632998633737091010678928914229939605961 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (635891929299454191708327592616668068191822892578388689565611033591850767641375843369864098990525806457349492273031857673386042155482302850415217114956692150692544459455982107 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082P05AtanShifted.lo) = N3.frac (635891929299454191708327592616668068191822892578388689565611033591850767641375843369864098990525806457349492273031857673386042155482302850415217114956692150692544459455982107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G013082P05AtanPositive.lo = N3.frac (635891929299071023311111084794209095774945697624876759718246788620757255079333169892436577301963160083393812664285305195478405540369343693673225442761518867936410718456124901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_607f6dcb4d057a1b
  have hBridge46 : q11EdgeS001G013082P05AtanPositive.hi = N3.frac (635891929299454191708327592616668068191822892578388689565611033591850767641375843369864098990525806457349492273031857673386042155482302850415217114956692150692544459455982107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c239d75f7ce9e9e2
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (635891929299071023311111084794209095774945697624876759718246788620757255079333169892436577301963160083393812664285305195478405540369343693673225442761518867936410718456124901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (635891929299071023311111084794209095774945697624876759718246788620757255079333169892436577301963160083393812664285305195478405540369343693673225442761518867936410718456124901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082P05AtanShifted.hi) = q11EdgeS001G013082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (635891929299454191708327592616668068191822892578388689565611033591850767641375843369864098990525806457349492273031857673386042155482302850415217114956692150692544459455982107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (635891929299454191708327592616668068191822892578388689565611033591850767641375843369864098990525806457349492273031857673386042155482302850415217114956692150692544459455982107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082P05AtanShifted.lo) = q11EdgeS001G013082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G013082P05AtanValue_exact : atanI q11EdgeS001G013082P05AtanArgument = q11EdgeS001G013082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G013082P05AtanArgument q11EdgeS001G013082P05AtanMagnitude q11EdgeS001G013082P05AtanPositive q11EdgeS001G013082P05AtanValue
    q11EdgeS001G013082P05AtanMagnitude_exact q11EdgeS001G013082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P05AtanArgument = N3.frac (59752806288689821117) (3672679815625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3672679815625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3672679815624999999 rfl
  have hInt7 : (0 : Int) * 3672679815625000000 ≤ (59752806288689821117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59752806288689821117 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G013082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082P05AtanPositive.lo = N3.frac (635891929299071023311111084794209095774945697624876759718246788620757255079333169892436577301963160083393812664285305195478405540369343693673225442761518867936410718456124901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_607f6dcb4d057a1b
  have hBridge10 : q11EdgeS001G013082P05AtanPositive.hi = N3.frac (635891929299454191708327592616668068191822892578388689565611033591850767641375843369864098990525806457349492273031857673386042155482302850415217114956692150692544459455982107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c239d75f7ce9e9e2
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1659612742359 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (635891929299071023311111084794209095774945697624876759718246788620757255079333169892436577301963160083393812664285305195478405540369343693673225442761518867936410718456124901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 147899195006002214685189106626525004628062273683508056304019286264081839011547635986134145367993384805052665537205014542711115503118554281833061977413182308587535535676850176 rfl
  have hInt13 : (635891929299071023311111084794209095774945697624876759718246788620757255079333169892436577301963160083393812664285305195478405540369343693673225442761518867936410718456124901 : Int) * 1099511627776 < ((1659612742359 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 273386176230231243985508407355187006262219557642234382102480312809890580585733979227342715514350480220266450710011966596175145414336895804130319523339508891412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G013082P05AtanPositive.lo) = N3.frac (1659612742359) 1099511627776 := root129_rdn_cert (1659612742359 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1659612742361 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (635891929299454191708327592616668068191822892578388689565611033591850767641375843369864098990525806457349492273031857673386042155482302850415217114956692150692544459455982107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 147911931905612219384593565701742471766575076668345829245769750995153526155462785625716720863922818472986271302419846667773379127254692543420855770242612323696921888300204031 rfl
  have hInt17 : (635891929299454191708327592616668068191822892578388689565611033591850767641375843369864098990525806457349492273031857673386042155482302850415217114956692150692544459455982107 : Int) * 1099511627776 ≤ (1659612742361 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 273373439330621239286103948279969539123706754657396609160729848078818893441818829587760140018421046552332844944797134471112881790200757542542525730510078876303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G013082P05AtanPositive.hi) = N3.frac (1659612742361) 1099511627776 := root129_rup_cert (1659612742361 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G013082P05AtanValue.lo = N3.frac (1659612742359) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G013082P05AtanValue.hi = N3.frac (1659612742361) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1659612742359 : Int) * 1099511627776 = (1659612742359 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G013082P05AtanPositive.lo) = q11EdgeS001G013082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1659612742361 : Int) * 1099511627776 = (1659612742361 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G013082P05AtanPositive.hi) = q11EdgeS001G013082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G013082P05 : EV := ⟨⟨((-809258146303 : Rat) / 1099511627776), ((-809258146301 : Rat) / 1099511627776)⟩, ⟨((935144217161 : Rat) / 2199023255552), ((467572108581 : Rat) / 1099511627776)⟩, ⟨((1659612742359 : Rat) / 1099511627776), ((1659612742361 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G013082P05AtU_exact : edge q11EdgeS001G013082P05U q11EdgeS001G013082Y = q11EdgeS001G013082P05 := by
  refine q11Edge082_exact q11EdgeS001G013082P05U q11EdgeS001G013082Y q11EdgeS001G013082P05LogArgument q11EdgeS001G013082P05AtanArgument q11EdgeS001G013082P05LogValue q11EdgeS001G013082P05AtanValue q11EdgeS001G013082P05
    q11EdgeS001G013082P05LogArgument_exact q11EdgeS001G013082P05AtanArgument_exact q11EdgeS001G013082P05LogValue_exact q11EdgeS001G013082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P05U = N3.frac (59752806288689821117) (39128346870181602500) := rfl
  have hBridge5 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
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
  have hInt17 : 0 < (39128346870181602500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39128346870181602499 rfl
  have hInt18 : (0 : Int) * 39128346870181602500 ≤ (59752806288689821117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59752806288689821117 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G013082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15651338748072641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15651338748072640 rfl
  have hInt22 : (0 : Int) * 15651338748072641 ≤ (1469071926250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1469071926250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G013082P05LogValue.lo = N3.frac (935144217161) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G013082P05LogValue.hi = N3.frac (467572108581) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (935144217161 : Int) * (2199023255552 : Int) = (935144217161 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P05LogValue.lo) = N3.frac (935144217161) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (467572108581 : Int) * (1099511627776 : Int) = (467572108581 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P05LogValue.hi) = N3.frac (467572108581) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G013082P05AtanValue.lo = N3.frac (1659612742359) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G013082P05AtanValue.hi = N3.frac (1659612742361) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((935144217161 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1263879038391 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1263879038391) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39128346870181602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86044144718834657443006382080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (59752806288689821117 : Int) * (-1263879038391 : Int) * (86044144718834657443006382080000 : Int) = (-75520319353312988652623765502747 : Int) * 39128346870181602500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P05LogValue.lo) - (1 : Rat))) = N3.frac (-75520319353312988652623765502747) (86044144718834657443006382080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1469071926250000 : Int) * (1659612742359 : Int) * (1075551808985433218037579776 : Int) = (152380655515398818688984375 : Int) * 15651338748072641 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G013082Y * q11EdgeS001G013082P05AtanValue.lo) = N3.frac (152380655515398818688984375) (1075551808985433218037579776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86044144718834657443006382080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86044144718834657443006382080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-75520319353312988652623765502747 : Int) * 1075551808985433218037579776 + (152380655515398818688984375 : Int) * 86044144718834657443006382080000) * (86044144718834657443006382080000 : Int) = (-63329866912081083157505015502747 : Int) * 86044144718834657443006382080000 * 1075551808985433218037579776 := rfl
  have hBridge57 : ((q11EdgeS001G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P05AtanValue.lo)) = N3.frac (-63329866912081083157505015502747) (86044144718834657443006382080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((467572108581 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-631939519195 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P05LogValue.hi) - (1 : Rat)) = N3.frac (-631939519195) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39128346870181602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8604414471883465744300638208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (59752806288689821117 : Int) * (-631939519195 : Int) * (8604414471883465744300638208000 : Int) = (-7552031935325323584633507568163 : Int) * 39128346870181602500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P05LogValue.hi) - (1 : Rat))) = N3.frac (-7552031935325323584633507568163) (8604414471883465744300638208000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1469071926250000 : Int) * (1659612742361 : Int) * (1075551808985433218037579776 : Int) = (152380655515582452679765625 : Int) * 15651338748072641 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G013082Y * q11EdgeS001G013082P05AtanValue.hi) = N3.frac (152380655515582452679765625) (1075551808985433218037579776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8604414471883465744300638208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8604414471883465744300638208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7552031935325323584633507568163 : Int) * 1075551808985433218037579776 + (152380655515582452679765625 : Int) * 8604414471883465744300638208000) * (8604414471883465744300638208000 : Int) = (-6332986691200663963195382568163 : Int) * 8604414471883465744300638208000 * 1075551808985433218037579776 := rfl
  have hBridge77 : ((q11EdgeS001G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P05AtanValue.hi)) = N3.frac (-6332986691200663963195382568163) (8604414471883465744300638208000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86044144718834657443006382080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-809258146303 : Int) * 86044144718834657443006382080000 ≤ (-63329866912081083157505015502747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51487590473789247149888480739328 rfl
  have hInt80 : (-63329866912081083157505015502747 : Int) * 1099511627776 < ((-809258146303 : Int)+1) * 86044144718834657443006382080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34556554245045410293117901340671 rfl
  have hBridge81 : (rdn ((q11EdgeS001G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P05AtanValue.lo))) = N3.frac (-809258146303) 1099511627776 := root129_rdn_cert (-809258146303 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8604414471883465744300638208000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-809258146301 : Int)-1) * 8604414471883465744300638208000 < (-6332986691200663963195382568163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4729496771112755753679702720511 rfl
  have hInt84 : (-6332986691200663963195382568163 : Int) * 1099511627776 ≤ (-809258146301 : Int) * 8604414471883465744300638208000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3874917700770709990620935487488 rfl
  have hBridge85 : (rup ((q11EdgeS001G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P05AtanValue.hi))) = N3.frac (-809258146301) 1099511627776 := root129_rup_cert (-809258146301 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G013082P05.g.lo = N3.frac (-809258146303) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-809258146303 : Int) * 1099511627776 = (-809258146303 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P05AtanValue.lo))) = q11EdgeS001G013082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G013082P05.g.hi = N3.frac (-809258146301) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-809258146301 : Int) * 1099511627776 = (-809258146301 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P05AtanValue.hi))) = q11EdgeS001G013082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G013082P05.l.lo = N3.frac (935144217161) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (935144217161 : Int) * 2199023255552 = (935144217161 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P05LogValue.lo) = q11EdgeS001G013082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G013082P05.l.hi = N3.frac (467572108581) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (467572108581 : Int) * 1099511627776 = (467572108581 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P05LogValue.hi) = q11EdgeS001G013082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G013082P05.a.lo = N3.frac (1659612742359) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1659612742359 : Int) * 1099511627776 = (1659612742359 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G013082P05AtanValue.lo = q11EdgeS001G013082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G013082P05.a.hi = N3.frac (1659612742361) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1659612742361 : Int) * 1099511627776 = (1659612742361 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G013082P05AtanValue.hi = q11EdgeS001G013082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G013082P05_exact : edge (q11EdgeS001G013082X - pinnedEdge 5) q11EdgeS001G013082Y = q11EdgeS001G013082P05 := by
  rw [q11EdgeS001G013082P05U_exact]
  exact q11EdgeS001G013082P05AtU_exact

end Li2Lean.P0.Q11Data
end
