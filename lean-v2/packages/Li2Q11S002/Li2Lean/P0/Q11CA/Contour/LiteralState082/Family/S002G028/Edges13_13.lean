/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G028.Coordinates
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
def q11EdgeS002G028082F04U : Rat := ((541926823913208601981 : Rat) / 78668547729368845000)
def q11EdgeS002G028082F04LogArgument : Rat := ((293907371433500237029658685958092477124361 : Rat) / 6188740401847984058415342056634025000000)
def q11EdgeS002G028082F04AtanArgument : Rat := ((541926823913208601981 : Rat) / 14922766393750000000)
theorem q11EdgeS002G028082F04U_exact : q11EdgeS002G028082X + frequencyEdge 4 = q11EdgeS002G028082F04U := by
  have hBridge1 : q11EdgeS002G028082X = N3.frac (187918359131048799481) (78668547729368845000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187918359131048799481 : Int) * 2 + (9 : Int) * 78668547729368845000) * (78668547729368845000 : Int) = (541926823913208601981 : Int) * 78668547729368845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G028082X + frequencyEdge 4) = N3.frac (541926823913208601981) (78668547729368845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G028082F04U = N3.frac (541926823913208601981) (78668547729368845000) := rfl
  have hInt9 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (541926823913208601981 : Int) * 78668547729368845000 = (541926823913208601981 : Int) * 78668547729368845000 := rfl
  have hBridge12 : (q11EdgeS002G028082X + frequencyEdge 4) = q11EdgeS002G028082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G028082F04LogArgument_exact : q11EdgeS002G028082F04U ^ 2 + q11EdgeS002G028082Y ^ 2 = q11EdgeS002G028082F04LogArgument := by
  have hBridge1 : q11EdgeS002G028082F04U = N3.frac (541926823913208601981) (78668547729368845000) := rfl
  have hInt2 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (541926823913208601981 : Int) * (541926823913208601981 : Int) * (6188740401847984058415342056634025000000 : Int) = (293684682476657802649619623458092477124361 : Int) * 78668547729368845000 * 78668547729368845000 := rfl
  have hBridge6 : (q11EdgeS002G028082F04U * q11EdgeS002G028082F04U) = N3.frac (293684682476657802649619623458092477124361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F04U ^ 2) = (q11EdgeS002G028082F04U * q11EdgeS002G028082F04U) := pow_two q11EdgeS002G028082F04U
  have hBridge8 : (q11EdgeS002G028082F04U ^ 2) = N3.frac (293684682476657802649619623458092477124361) (6188740401847984058415342056634025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
  have hInt10 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247549616073919362336613682265361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2984553278750000 : Int) * (2984553278750000 : Int) * (247549616073919362336613682265361 : Int) = (8907558273697375201562500000000 : Int) * 15733709545873769 * 15733709545873769 := rfl
  have hBridge14 : (q11EdgeS002G028082Y * q11EdgeS002G028082Y) = N3.frac (8907558273697375201562500000000) (247549616073919362336613682265361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G028082Y ^ 2) = (q11EdgeS002G028082Y * q11EdgeS002G028082Y) := pow_two q11EdgeS002G028082Y
  have hBridge16 : (q11EdgeS002G028082Y ^ 2) = N3.frac (8907558273697375201562500000000) (247549616073919362336613682265361) := hBridge15.trans hBridge14
  have hInt17 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (247549616073919362336613682265361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((293684682476657802649619623458092477124361 : Int) * 247549616073919362336613682265361 + (8907558273697375201562500000000 : Int) * 6188740401847984058415342056634025000000) * (6188740401847984058415342056634025000000 : Int) = (293907371433500237029658685958092477124361 : Int) * 6188740401847984058415342056634025000000 * 247549616073919362336613682265361 := rfl
  have hBridge21 : ((q11EdgeS002G028082F04U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = N3.frac (293907371433500237029658685958092477124361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G028082F04LogArgument = N3.frac (293907371433500237029658685958092477124361) (6188740401847984058415342056634025000000) := rfl
  have hInt23 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (293907371433500237029658685958092477124361 : Int) * 6188740401847984058415342056634025000000 = (293907371433500237029658685958092477124361 : Int) * 6188740401847984058415342056634025000000 := rfl
  have hBridge26 : ((q11EdgeS002G028082F04U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = q11EdgeS002G028082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G028082F04AtanArgument_exact : q11EdgeS002G028082F04U / q11EdgeS002G028082Y = q11EdgeS002G028082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G028082F04U = N3.frac (541926823913208601981) (78668547729368845000) := rfl
  have hBridge2 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2984553278750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (541926823913208601981 : Int) * 15733709545873769 * (14922766393750000000 : Int) = (541926823913208601981 : Int) * 78668547729368845000 * (2984553278750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G028082F04U / q11EdgeS002G028082Y) = N3.frac (541926823913208601981) (14922766393750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G028082F04AtanArgument = N3.frac (541926823913208601981) (14922766393750000000) := rfl
  have hInt10 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (541926823913208601981 : Int) * 14922766393750000000 = (541926823913208601981 : Int) * 14922766393750000000 := rfl
  have hBridge13 : (q11EdgeS002G028082F04U / q11EdgeS002G028082Y) = q11EdgeS002G028082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G028082F04LogK : Int := 6
def q11EdgeS002G028082F04LogDown : Rat := ((203970835161 : Rat) / 274877906944)
def q11EdgeS002G028082F04LogUp : Rat := ((815883340645 : Rat) / 1099511627776)
def q11EdgeS002G028082F04LogY : Rat := ((-70907071783 : Rat) / 478848742105)
theorem q11EdgeS002G028082F04LogK_exact : logRed q11EdgeS002G028082F04LogArgument = q11EdgeS002G028082F04LogK := by
  have hBridge1 : q11EdgeS002G028082F04LogArgument = N3.frac (293907371433500237029658685958092477124361) (6188740401847984058415342056634025000000) := rfl
  have hInt2 : (6188740401847984058415342056634025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2906737536018754914400635061618220989241 : Int) * 293907371433500237029658685958092477124361 + (-138042886465759724041033301383413882388656 : Int) * 6188740401847984058415342056634025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G028082F04LogArgument.num = (293907371433500237029658685958092477124361 : Int) ∧ q11EdgeS002G028082F04LogArgument.den = (6188740401847984058415342056634025000000 : Nat) := N3.canonical hInt2 (2906737536018754914400635061618220989241) (-138042886465759724041033301383413882388656) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 293907371433500237029658685958092477124361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (293907371433500237029658685958092477124361 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 293907371433500237029658685958092477124361 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6188740401847984058415342056634025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6188740401847984058415342056634025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6188740401847984058415342056634025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (198039692859135489869290945812288800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (293907371433500237029658685958092477124361 : Int) * 1 * (198039692859135489869290945812288800000000 : Int) = (293907371433500237029658685958092477124361 : Int) * 6188740401847984058415342056634025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G028082F04LogArgument / pow2z (5 : Int)) = N3.frac (293907371433500237029658685958092477124361) (198039692859135489869290945812288800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (198039692859135489869290945812288800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198039692859135489869290945812288799999999 rfl
  have hInt41 : (4 : Int) * 198039692859135489869290945812288800000000 < (293907371433500237029658685958092477124361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89563342863958751611812274625122231373082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G028082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G028082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G028082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 293907371433500237029658685958092477124361 : Int) - (Nat.log2 6188740401847984058415342056634025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G028082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G028082F04LogDown_exact : rdn (q11EdgeS002G028082F04LogArgument / pow2z q11EdgeS002G028082F04LogK) = q11EdgeS002G028082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G028082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G028082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F04LogArgument = N3.frac (293907371433500237029658685958092477124361) (6188740401847984058415342056634025000000) := rfl
  have hInt10 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (396079385718270979738581891624577600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293907371433500237029658685958092477124361 : Int) * 1 * (396079385718270979738581891624577600000000 : Int) = (293907371433500237029658685958092477124361 : Int) * 6188740401847984058415342056634025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F04LogArgument / pow2z q11EdgeS002G028082F04LogK) = N3.frac (293907371433500237029658685958092477124361) (396079385718270979738581891624577600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (396079385718270979738581891624577600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (815883340644 : Int) * 396079385718270979738581891624577600000000 ≤ (293907371433500237029658685958092477124361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166937777008821433654317059534232293851136 rfl
  have hInt18 : (293907371433500237029658685958092477124361 : Int) * 1099511627776 < ((815883340644 : Int)+1) * 396079385718270979738581891624577600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229141608709449546084264832090345306148863 rfl
  have hBridge19 : (rdn (q11EdgeS002G028082F04LogArgument / pow2z q11EdgeS002G028082F04LogK)) = N3.frac (815883340644) 1099511627776 := root129_rdn_cert (815883340644 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082F04LogDown = N3.frac (203970835161) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815883340644 : Int) * 274877906944 = (203970835161 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G028082F04LogArgument / pow2z q11EdgeS002G028082F04LogK)) = q11EdgeS002G028082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082F04LogUp_exact : rup (q11EdgeS002G028082F04LogArgument / pow2z q11EdgeS002G028082F04LogK) = q11EdgeS002G028082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G028082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G028082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F04LogArgument = N3.frac (293907371433500237029658685958092477124361) (6188740401847984058415342056634025000000) := rfl
  have hInt10 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (396079385718270979738581891624577600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293907371433500237029658685958092477124361 : Int) * 1 * (396079385718270979738581891624577600000000 : Int) = (293907371433500237029658685958092477124361 : Int) * 6188740401847984058415342056634025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F04LogArgument / pow2z q11EdgeS002G028082F04LogK) = N3.frac (293907371433500237029658685958092477124361) (396079385718270979738581891624577600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (396079385718270979738581891624577600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((815883340645 : Int)-1) * 396079385718270979738581891624577600000000 < (293907371433500237029658685958092477124361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166937777008821433654317059534232293851135 rfl
  have hInt18 : (293907371433500237029658685958092477124361 : Int) * 1099511627776 ≤ (815883340645 : Int) * 396079385718270979738581891624577600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229141608709449546084264832090345306148864 rfl
  have hBridge19 : (rup (q11EdgeS002G028082F04LogArgument / pow2z q11EdgeS002G028082F04LogK)) = N3.frac (815883340645) 1099511627776 := root129_rup_cert (815883340645 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082F04LogUp = N3.frac (815883340645) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815883340645 : Int) * 1099511627776 = (815883340645 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G028082F04LogArgument / pow2z q11EdgeS002G028082F04LogK)) = q11EdgeS002G028082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082F04LogY_exact : logCoordinate q11EdgeS002G028082F04LogDown = q11EdgeS002G028082F04LogY := by
  have hBridge1 : q11EdgeS002G028082F04LogDown = N3.frac (203970835161) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((203970835161 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-70907071783 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G028082F04LogDown - (1 : Rat)) = N3.frac (-70907071783) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((203970835161 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (478848742105 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G028082F04LogDown + (1 : Rat)) = N3.frac (478848742105) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-70907071783 : Int) * 274877906944 * (478848742105 : Int) = (-70907071783 : Int) * 274877906944 * (478848742105 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G028082F04LogDown - (1 : Rat)) / (q11EdgeS002G028082F04LogDown + (1 : Rat))) = N3.frac (-70907071783) (478848742105) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G028082F04LogDown = ((q11EdgeS002G028082F04LogDown - (1 : Rat)) / (q11EdgeS002G028082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G028082F04LogDown = N3.frac (-70907071783) (478848742105) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G028082F04LogY = N3.frac (-70907071783) (478848742105) := rfl
  have hInt23 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-70907071783 : Int) * 478848742105 = (-70907071783 : Int) * 478848742105 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G028082F04LogDown = q11EdgeS002G028082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G028082F04LogH0 : Rat := ((442508480636644582555785187467734587236193504146884958310664912518109758701387797247933543078662299062973475113368321212 : Rat) / 439255030250869936565160711912138582593784356657922615663685724898291821914011830608634780460173022554166160793876953125)
def q11EdgeS002G028082F04LogH1 : Rat := ((647090593172615188153298072777179102640390310556927929059225104820614173173525258828788824453383 : Rat) / 1915667105206867735029143484774377392673641824796784687297974308638592028157296644904879208203125)
def q11EdgeS002G028082F04LogH2 : Rat := ((1697535633792194048577015256619984623859806127733420651554742979885141472 : Rat) / 8354555338559819536706364723508967433523166447874398483358992601391453125)
def q11EdgeS002G028082F04LogH3 : Rat := ((5295456888830812062527131871466308756648765086223 : Rat) / 36435659784177908315590017800072444761306917583125)
def q11EdgeS002G028082F04LogH4 : Rat := ((2567507611430504431333076 : Rat) / 22700315663738539183271475)
def q11EdgeS002G028082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082F04LogP1 : Rat := ((5027812828839514799089 : Rat) / 229296117815540799831025)
def q11EdgeS002G028082F04LogP2 : Rat := ((25278901841843204137015818925273444035229921 : Rat) / 52576709645278366977763373448877986668552550625)
def q11EdgeS002G028082F04LogP3 : Rat := ((127097586979394101125656353605941844181134820006849720566236341969 : Rat) / 12055635409177228768696052992076432083006012190294947306434332758140625)
def q11EdgeS002G028082F04LogP4 : Rat := ((639022878329543738504806995769115603636635411622253615073211124596512672276995333666241 : Rat) / 2764310397123907265554319602849029426657491810673570977341954269319757616388595447193187890625)
def q11EdgeS002G028082F04LogP5 : Rat := ((3212887425587232383155647556556002156493069732331651951482464110618243517030558190159931008038952830896854449 : Rat) / 633845642497647816111343018632234606917437744095126429529128030156265255287174358742618730822760494306156076181640625)
def q11EdgeS002G028082F04LogP6 : Rat := ((16153796615984648950634415737487591269069325408500936205254040467980291399286404714264550302698856103862042273247392326434310796961 : Rat) / 145338345119007808119802624456087581161523144850003037980763837341545234845743082775098962145419183127046949158468398770606542652207275390625)
theorem q11EdgeS002G028082F04LogH6_exact : hsum (q11EdgeS002G028082F04LogY ^ 2) 6 0 = q11EdgeS002G028082F04LogH6 := by
  have hBridge1 : q11EdgeS002G028082F04LogY = N3.frac (-70907071783) (478848742105) := rfl
  have hInt2 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70907071783 : Int) * (-70907071783 : Int) * (229296117815540799831025 : Int) = (5027812828839514799089 : Int) * 478848742105 * 478848742105 := rfl
  have hBridge6 : (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) = N3.frac (5027812828839514799089) (229296117815540799831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F04LogY ^ 2) = (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) := pow_two q11EdgeS002G028082F04LogY
  have hBridge8 : (q11EdgeS002G028082F04LogY ^ 2) = N3.frac (5027812828839514799089) (229296117815540799831025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G028082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G028082F04LogH5_exact : hsum (q11EdgeS002G028082F04LogY ^ 2) 5 1 = q11EdgeS002G028082F04LogH5 := by
  have hBridge1 : q11EdgeS002G028082F04LogY = N3.frac (-70907071783) (478848742105) := rfl
  have hInt2 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70907071783 : Int) * (-70907071783 : Int) * (229296117815540799831025 : Int) = (5027812828839514799089 : Int) * 478848742105 * 478848742105 := rfl
  have hBridge6 : (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) = N3.frac (5027812828839514799089) (229296117815540799831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F04LogY ^ 2) = (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) := pow_two q11EdgeS002G028082F04LogY
  have hBridge8 : (q11EdgeS002G028082F04LogY ^ 2) = N3.frac (5027812828839514799089) (229296117815540799831025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5027812828839514799089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 229296117815540799831025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G028082F04LogY ^ 2) * q11EdgeS002G028082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082F04LogY ^ 2) * q11EdgeS002G028082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082F04LogY ^ 2) * q11EdgeS002G028082F04LogH6)) = q11EdgeS002G028082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F04LogY ^ 2) 5 0 q11EdgeS002G028082F04LogH6 q11EdgeS002G028082F04LogH5 q11EdgeS002G028082F04LogH6_exact hBridge32
theorem q11EdgeS002G028082F04LogH4_exact : hsum (q11EdgeS002G028082F04LogY ^ 2) 4 2 = q11EdgeS002G028082F04LogH4 := by
  have hBridge1 : q11EdgeS002G028082F04LogY = N3.frac (-70907071783) (478848742105) := rfl
  have hInt2 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70907071783 : Int) * (-70907071783 : Int) * (229296117815540799831025 : Int) = (5027812828839514799089 : Int) * 478848742105 * 478848742105 := rfl
  have hBridge6 : (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) = N3.frac (5027812828839514799089) (229296117815540799831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F04LogY ^ 2) = (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) := pow_two q11EdgeS002G028082F04LogY
  have hBridge8 : (q11EdgeS002G028082F04LogY ^ 2) = N3.frac (5027812828839514799089) (229296117815540799831025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F04LogH4 = N3.frac (2567507611430504431333076) (22700315663738539183271475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2522257295970948798141275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5027812828839514799089 : Int) * (1 : Int) * (2522257295970948798141275 : Int) = (5027812828839514799089 : Int) * 229296117815540799831025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G028082F04LogY ^ 2) * q11EdgeS002G028082F04LogH5) = N3.frac (5027812828839514799089) (2522257295970948798141275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2522257295970948798141275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22700315663738539183271475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2522257295970948798141275 + (5027812828839514799089 : Int) * 9) * (22700315663738539183271475 : Int) = (2567507611430504431333076 : Int) * 9 * 2522257295970948798141275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082F04LogY ^ 2) * q11EdgeS002G028082F04LogH5)) = N3.frac (2567507611430504431333076) (22700315663738539183271475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22700315663738539183271475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22700315663738539183271475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2567507611430504431333076 : Int) * 22700315663738539183271475 = (2567507611430504431333076 : Int) * 22700315663738539183271475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082F04LogY ^ 2) * q11EdgeS002G028082F04LogH5)) = q11EdgeS002G028082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F04LogY ^ 2) 4 1 q11EdgeS002G028082F04LogH5 q11EdgeS002G028082F04LogH4 q11EdgeS002G028082F04LogH5_exact hBridge32
theorem q11EdgeS002G028082F04LogH3_exact : hsum (q11EdgeS002G028082F04LogY ^ 2) 3 3 = q11EdgeS002G028082F04LogH3 := by
  have hBridge1 : q11EdgeS002G028082F04LogY = N3.frac (-70907071783) (478848742105) := rfl
  have hInt2 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70907071783 : Int) * (-70907071783 : Int) * (229296117815540799831025 : Int) = (5027812828839514799089 : Int) * 478848742105 * 478848742105 := rfl
  have hBridge6 : (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) = N3.frac (5027812828839514799089) (229296117815540799831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F04LogY ^ 2) = (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) := pow_two q11EdgeS002G028082F04LogY
  have hBridge8 : (q11EdgeS002G028082F04LogY ^ 2) = N3.frac (5027812828839514799089) (229296117815540799831025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F04LogH3 = N3.frac (5295456888830812062527131871466308756648765086223) (36435659784177908315590017800072444761306917583125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F04LogH4 = N3.frac (2567507611430504431333076) (22700315663738539183271475) := rfl
  have hInt19 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22700315663738539183271475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5205094254882558330798573971438920680186702511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5027812828839514799089 : Int) * (2567507611430504431333076 : Int) * (5205094254882558330798573971438920680186702511875 : Int) = (12908947706893390246936842861055439494580367764 : Int) * 229296117815540799831025 * 22700315663738539183271475 := rfl
  have hBridge23 : ((q11EdgeS002G028082F04LogY ^ 2) * q11EdgeS002G028082F04LogH4) = N3.frac (12908947706893390246936842861055439494580367764) (5205094254882558330798573971438920680186702511875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5205094254882558330798573971438920680186702511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36435659784177908315590017800072444761306917583125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5205094254882558330798573971438920680186702511875 + (12908947706893390246936842861055439494580367764 : Int) * 7) * (36435659784177908315590017800072444761306917583125 : Int) = (5295456888830812062527131871466308756648765086223 : Int) * 7 * 5205094254882558330798573971438920680186702511875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082F04LogY ^ 2) * q11EdgeS002G028082F04LogH4)) = N3.frac (5295456888830812062527131871466308756648765086223) (36435659784177908315590017800072444761306917583125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36435659784177908315590017800072444761306917583125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36435659784177908315590017800072444761306917583125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5295456888830812062527131871466308756648765086223 : Int) * 36435659784177908315590017800072444761306917583125 = (5295456888830812062527131871466308756648765086223 : Int) * 36435659784177908315590017800072444761306917583125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082F04LogY ^ 2) * q11EdgeS002G028082F04LogH4)) = q11EdgeS002G028082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F04LogY ^ 2) 3 2 q11EdgeS002G028082F04LogH4 q11EdgeS002G028082F04LogH3 q11EdgeS002G028082F04LogH4_exact hBridge32
theorem q11EdgeS002G028082F04LogH2_exact : hsum (q11EdgeS002G028082F04LogY ^ 2) 2 4 = q11EdgeS002G028082F04LogH2 := by
  have hBridge1 : q11EdgeS002G028082F04LogY = N3.frac (-70907071783) (478848742105) := rfl
  have hInt2 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70907071783 : Int) * (-70907071783 : Int) * (229296117815540799831025 : Int) = (5027812828839514799089 : Int) * 478848742105 * 478848742105 := rfl
  have hBridge6 : (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) = N3.frac (5027812828839514799089) (229296117815540799831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F04LogY ^ 2) = (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) := pow_two q11EdgeS002G028082F04LogY
  have hBridge8 : (q11EdgeS002G028082F04LogY ^ 2) = N3.frac (5027812828839514799089) (229296117815540799831025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F04LogH2 = N3.frac (1697535633792194048577015256619984623859806127733420651554742979885141472) (8354555338559819536706364723508967433523166447874398483358992601391453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F04LogH3 = N3.frac (5295456888830812062527131871466308756648765086223) (36435659784177908315590017800072444761306917583125) := rfl
  have hInt19 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36435659784177908315590017800072444761306917583125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8354555338559819536706364723508967433523166447874398483358992601391453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5027812828839514799089 : Int) * (5295456888830812062527131871466308756648765086223 : Int) * (8354555338559819536706364723508967433523166447874398483358992601391453125 : Int) = (26624566080230141235742311918191137155172838158540954882944459606850847 : Int) * 229296117815540799831025 * 36435659784177908315590017800072444761306917583125 := rfl
  have hBridge23 : ((q11EdgeS002G028082F04LogY ^ 2) * q11EdgeS002G028082F04LogH3) = N3.frac (26624566080230141235742311918191137155172838158540954882944459606850847) (8354555338559819536706364723508967433523166447874398483358992601391453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8354555338559819536706364723508967433523166447874398483358992601391453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8354555338559819536706364723508967433523166447874398483358992601391453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8354555338559819536706364723508967433523166447874398483358992601391453125 + (26624566080230141235742311918191137155172838158540954882944459606850847 : Int) * 5) * (8354555338559819536706364723508967433523166447874398483358992601391453125 : Int) = (1697535633792194048577015256619984623859806127733420651554742979885141472 : Int) * 5 * 8354555338559819536706364723508967433523166447874398483358992601391453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082F04LogY ^ 2) * q11EdgeS002G028082F04LogH3)) = N3.frac (1697535633792194048577015256619984623859806127733420651554742979885141472) (8354555338559819536706364723508967433523166447874398483358992601391453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8354555338559819536706364723508967433523166447874398483358992601391453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8354555338559819536706364723508967433523166447874398483358992601391453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1697535633792194048577015256619984623859806127733420651554742979885141472 : Int) * 8354555338559819536706364723508967433523166447874398483358992601391453125 = (1697535633792194048577015256619984623859806127733420651554742979885141472 : Int) * 8354555338559819536706364723508967433523166447874398483358992601391453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082F04LogY ^ 2) * q11EdgeS002G028082F04LogH3)) = q11EdgeS002G028082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F04LogY ^ 2) 2 3 q11EdgeS002G028082F04LogH3 q11EdgeS002G028082F04LogH2 q11EdgeS002G028082F04LogH3_exact hBridge32
theorem q11EdgeS002G028082F04LogH1_exact : hsum (q11EdgeS002G028082F04LogY ^ 2) 1 5 = q11EdgeS002G028082F04LogH1 := by
  have hBridge1 : q11EdgeS002G028082F04LogY = N3.frac (-70907071783) (478848742105) := rfl
  have hInt2 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70907071783 : Int) * (-70907071783 : Int) * (229296117815540799831025 : Int) = (5027812828839514799089 : Int) * 478848742105 * 478848742105 := rfl
  have hBridge6 : (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) = N3.frac (5027812828839514799089) (229296117815540799831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F04LogY ^ 2) = (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) := pow_two q11EdgeS002G028082F04LogY
  have hBridge8 : (q11EdgeS002G028082F04LogY ^ 2) = N3.frac (5027812828839514799089) (229296117815540799831025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F04LogH1 = N3.frac (647090593172615188153298072777179102640390310556927929059225104820614173173525258828788824453383) (1915667105206867735029143484774377392673641824796784687297974308638592028157296644904879208203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F04LogH2 = N3.frac (1697535633792194048577015256619984623859806127733420651554742979885141472) (8354555338559819536706364723508967433523166447874398483358992601391453125) := rfl
  have hInt19 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8354555338559819536706364723508967433523166447874398483358992601391453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1915667105206867735029143484774377392673641824796784687297974308638592028157296644904879208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5027812828839514799089 : Int) * (1697535633792194048577015256619984623859806127733420651554742979885141472 : Int) * (1915667105206867735029143484774377392673641824796784687297974308638592028157296644904879208203125 : Int) = (8534891436992609810250244519053305082509702291333033293233668607750163787759710527162421719008 : Int) * 229296117815540799831025 * 8354555338559819536706364723508967433523166447874398483358992601391453125 := rfl
  have hBridge23 : ((q11EdgeS002G028082F04LogY ^ 2) * q11EdgeS002G028082F04LogH2) = N3.frac (8534891436992609810250244519053305082509702291333033293233668607750163787759710527162421719008) (1915667105206867735029143484774377392673641824796784687297974308638592028157296644904879208203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1915667105206867735029143484774377392673641824796784687297974308638592028157296644904879208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1915667105206867735029143484774377392673641824796784687297974308638592028157296644904879208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1915667105206867735029143484774377392673641824796784687297974308638592028157296644904879208203125 + (8534891436992609810250244519053305082509702291333033293233668607750163787759710527162421719008 : Int) * 3) * (1915667105206867735029143484774377392673641824796784687297974308638592028157296644904879208203125 : Int) = (647090593172615188153298072777179102640390310556927929059225104820614173173525258828788824453383 : Int) * 3 * 1915667105206867735029143484774377392673641824796784687297974308638592028157296644904879208203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082F04LogY ^ 2) * q11EdgeS002G028082F04LogH2)) = N3.frac (647090593172615188153298072777179102640390310556927929059225104820614173173525258828788824453383) (1915667105206867735029143484774377392673641824796784687297974308638592028157296644904879208203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1915667105206867735029143484774377392673641824796784687297974308638592028157296644904879208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1915667105206867735029143484774377392673641824796784687297974308638592028157296644904879208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (647090593172615188153298072777179102640390310556927929059225104820614173173525258828788824453383 : Int) * 1915667105206867735029143484774377392673641824796784687297974308638592028157296644904879208203125 = (647090593172615188153298072777179102640390310556927929059225104820614173173525258828788824453383 : Int) * 1915667105206867735029143484774377392673641824796784687297974308638592028157296644904879208203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082F04LogY ^ 2) * q11EdgeS002G028082F04LogH2)) = q11EdgeS002G028082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F04LogY ^ 2) 1 4 q11EdgeS002G028082F04LogH2 q11EdgeS002G028082F04LogH1 q11EdgeS002G028082F04LogH2_exact hBridge32
theorem q11EdgeS002G028082F04LogH0_exact : hsum (q11EdgeS002G028082F04LogY ^ 2) 0 6 = q11EdgeS002G028082F04LogH0 := by
  have hBridge1 : q11EdgeS002G028082F04LogY = N3.frac (-70907071783) (478848742105) := rfl
  have hInt2 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70907071783 : Int) * (-70907071783 : Int) * (229296117815540799831025 : Int) = (5027812828839514799089 : Int) * 478848742105 * 478848742105 := rfl
  have hBridge6 : (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) = N3.frac (5027812828839514799089) (229296117815540799831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F04LogY ^ 2) = (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) := pow_two q11EdgeS002G028082F04LogY
  have hBridge8 : (q11EdgeS002G028082F04LogY ^ 2) = N3.frac (5027812828839514799089) (229296117815540799831025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F04LogH0 = N3.frac (442508480636644582555785187467734587236193504146884958310664912518109758701387797247933543078662299062973475113368321212) (439255030250869936565160711912138582593784356657922615663685724898291821914011830608634780460173022554166160793876953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F04LogH1 = N3.frac (647090593172615188153298072777179102640390310556927929059225104820614173173525258828788824453383) (1915667105206867735029143484774377392673641824796784687297974308638592028157296644904879208203125) := rfl
  have hInt19 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1915667105206867735029143484774377392673641824796784687297974308638592028157296644904879208203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (439255030250869936565160711912138582593784356657922615663685724898291821914011830608634780460173022554166160793876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5027812828839514799089 : Int) * (647090593172615188153298072777179102640390310556927929059225104820614173173525258828788824453383 : Int) * (439255030250869936565160711912138582593784356657922615663685724898291821914011830608634780460173022554166160793876953125 : Int) = (3253450385774645990624475555596004642409147488962342646979187619817936787375966639298762618489276508807314319491368087 : Int) * 229296117815540799831025 * 1915667105206867735029143484774377392673641824796784687297974308638592028157296644904879208203125 := rfl
  have hBridge23 : ((q11EdgeS002G028082F04LogY ^ 2) * q11EdgeS002G028082F04LogH1) = N3.frac (3253450385774645990624475555596004642409147488962342646979187619817936787375966639298762618489276508807314319491368087) (439255030250869936565160711912138582593784356657922615663685724898291821914011830608634780460173022554166160793876953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (439255030250869936565160711912138582593784356657922615663685724898291821914011830608634780460173022554166160793876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (439255030250869936565160711912138582593784356657922615663685724898291821914011830608634780460173022554166160793876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 439255030250869936565160711912138582593784356657922615663685724898291821914011830608634780460173022554166160793876953125 + (3253450385774645990624475555596004642409147488962342646979187619817936787375966639298762618489276508807314319491368087 : Int) * 1) * (439255030250869936565160711912138582593784356657922615663685724898291821914011830608634780460173022554166160793876953125 : Int) = (442508480636644582555785187467734587236193504146884958310664912518109758701387797247933543078662299062973475113368321212 : Int) * 1 * 439255030250869936565160711912138582593784356657922615663685724898291821914011830608634780460173022554166160793876953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082F04LogY ^ 2) * q11EdgeS002G028082F04LogH1)) = N3.frac (442508480636644582555785187467734587236193504146884958310664912518109758701387797247933543078662299062973475113368321212) (439255030250869936565160711912138582593784356657922615663685724898291821914011830608634780460173022554166160793876953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (439255030250869936565160711912138582593784356657922615663685724898291821914011830608634780460173022554166160793876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (439255030250869936565160711912138582593784356657922615663685724898291821914011830608634780460173022554166160793876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (442508480636644582555785187467734587236193504146884958310664912518109758701387797247933543078662299062973475113368321212 : Int) * 439255030250869936565160711912138582593784356657922615663685724898291821914011830608634780460173022554166160793876953125 = (442508480636644582555785187467734587236193504146884958310664912518109758701387797247933543078662299062973475113368321212 : Int) * 439255030250869936565160711912138582593784356657922615663685724898291821914011830608634780460173022554166160793876953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082F04LogY ^ 2) * q11EdgeS002G028082F04LogH1)) = q11EdgeS002G028082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F04LogY ^ 2) 0 5 q11EdgeS002G028082F04LogH1 q11EdgeS002G028082F04LogH0 q11EdgeS002G028082F04LogH1_exact hBridge32
theorem q11EdgeS002G028082F04LogP0_exact : (q11EdgeS002G028082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G028082F04LogP0 := by
  have hBridge1 : q11EdgeS002G028082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G028082F04LogP1_exact : (q11EdgeS002G028082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G028082F04LogP1 := by
  have hBridge1 : q11EdgeS002G028082F04LogP1 = N3.frac (5027812828839514799089) (229296117815540799831025) := rfl
  have hBridge2 : q11EdgeS002G028082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082F04LogY = N3.frac (-70907071783) (478848742105) := rfl
  have hInt4 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70907071783 : Int) * (-70907071783 : Int) * (229296117815540799831025 : Int) = (5027812828839514799089 : Int) * 478848742105 * 478848742105 := rfl
  have hBridge8 : (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) = N3.frac (5027812828839514799089) (229296117815540799831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F04LogY ^ 2) = (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) := pow_two q11EdgeS002G028082F04LogY
  have hBridge10 : (q11EdgeS002G028082F04LogY ^ 2) = N3.frac (5027812828839514799089) (229296117815540799831025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5027812828839514799089 : Int) * (229296117815540799831025 : Int) = (5027812828839514799089 : Int) * 1 * 229296117815540799831025 := rfl
  have hBridge15 : (q11EdgeS002G028082F04LogP0 * (q11EdgeS002G028082F04LogY ^ 2)) = N3.frac (5027812828839514799089) (229296117815540799831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5027812828839514799089 : Int) * 229296117815540799831025 = (5027812828839514799089 : Int) * 229296117815540799831025 := rfl
  have hBridge19 : (q11EdgeS002G028082F04LogP0 * (q11EdgeS002G028082F04LogY ^ 2)) = q11EdgeS002G028082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F04LogY ^ 2) 0 q11EdgeS002G028082F04LogP0 q11EdgeS002G028082F04LogP1 q11EdgeS002G028082F04LogP0_exact hBridge19
theorem q11EdgeS002G028082F04LogP2_exact : (q11EdgeS002G028082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G028082F04LogP2 := by
  have hBridge1 : q11EdgeS002G028082F04LogP2 = N3.frac (25278901841843204137015818925273444035229921) (52576709645278366977763373448877986668552550625) := rfl
  have hBridge2 : q11EdgeS002G028082F04LogP1 = N3.frac (5027812828839514799089) (229296117815540799831025) := rfl
  have hBridge3 : q11EdgeS002G028082F04LogY = N3.frac (-70907071783) (478848742105) := rfl
  have hInt4 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70907071783 : Int) * (-70907071783 : Int) * (229296117815540799831025 : Int) = (5027812828839514799089 : Int) * 478848742105 * 478848742105 := rfl
  have hBridge8 : (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) = N3.frac (5027812828839514799089) (229296117815540799831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F04LogY ^ 2) = (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) := pow_two q11EdgeS002G028082F04LogY
  have hBridge10 : (q11EdgeS002G028082F04LogY ^ 2) = N3.frac (5027812828839514799089) (229296117815540799831025) := hBridge9.trans hBridge8
  have hInt11 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52576709645278366977763373448877986668552550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5027812828839514799089 : Int) * (5027812828839514799089 : Int) * (52576709645278366977763373448877986668552550625 : Int) = (25278901841843204137015818925273444035229921 : Int) * 229296117815540799831025 * 229296117815540799831025 := rfl
  have hBridge15 : (q11EdgeS002G028082F04LogP1 * (q11EdgeS002G028082F04LogY ^ 2)) = N3.frac (25278901841843204137015818925273444035229921) (52576709645278366977763373448877986668552550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52576709645278366977763373448877986668552550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52576709645278366977763373448877986668552550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25278901841843204137015818925273444035229921 : Int) * 52576709645278366977763373448877986668552550625 = (25278901841843204137015818925273444035229921 : Int) * 52576709645278366977763373448877986668552550625 := rfl
  have hBridge19 : (q11EdgeS002G028082F04LogP1 * (q11EdgeS002G028082F04LogY ^ 2)) = q11EdgeS002G028082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F04LogY ^ 2) 1 q11EdgeS002G028082F04LogP1 q11EdgeS002G028082F04LogP2 q11EdgeS002G028082F04LogP1_exact hBridge19
theorem q11EdgeS002G028082F04LogP3_exact : (q11EdgeS002G028082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G028082F04LogP3 := by
  have hBridge1 : q11EdgeS002G028082F04LogP3 = N3.frac (127097586979394101125656353605941844181134820006849720566236341969) (12055635409177228768696052992076432083006012190294947306434332758140625) := rfl
  have hBridge2 : q11EdgeS002G028082F04LogP2 = N3.frac (25278901841843204137015818925273444035229921) (52576709645278366977763373448877986668552550625) := rfl
  have hBridge3 : q11EdgeS002G028082F04LogY = N3.frac (-70907071783) (478848742105) := rfl
  have hInt4 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70907071783 : Int) * (-70907071783 : Int) * (229296117815540799831025 : Int) = (5027812828839514799089 : Int) * 478848742105 * 478848742105 := rfl
  have hBridge8 : (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) = N3.frac (5027812828839514799089) (229296117815540799831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F04LogY ^ 2) = (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) := pow_two q11EdgeS002G028082F04LogY
  have hBridge10 : (q11EdgeS002G028082F04LogY ^ 2) = N3.frac (5027812828839514799089) (229296117815540799831025) := hBridge9.trans hBridge8
  have hInt11 : (52576709645278366977763373448877986668552550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12055635409177228768696052992076432083006012190294947306434332758140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25278901841843204137015818925273444035229921 : Int) * (5027812828839514799089 : Int) * (12055635409177228768696052992076432083006012190294947306434332758140625 : Int) = (127097586979394101125656353605941844181134820006849720566236341969 : Int) * 52576709645278366977763373448877986668552550625 * 229296117815540799831025 := rfl
  have hBridge15 : (q11EdgeS002G028082F04LogP2 * (q11EdgeS002G028082F04LogY ^ 2)) = N3.frac (127097586979394101125656353605941844181134820006849720566236341969) (12055635409177228768696052992076432083006012190294947306434332758140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12055635409177228768696052992076432083006012190294947306434332758140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12055635409177228768696052992076432083006012190294947306434332758140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127097586979394101125656353605941844181134820006849720566236341969 : Int) * 12055635409177228768696052992076432083006012190294947306434332758140625 = (127097586979394101125656353605941844181134820006849720566236341969 : Int) * 12055635409177228768696052992076432083006012190294947306434332758140625 := rfl
  have hBridge19 : (q11EdgeS002G028082F04LogP2 * (q11EdgeS002G028082F04LogY ^ 2)) = q11EdgeS002G028082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F04LogY ^ 2) 2 q11EdgeS002G028082F04LogP2 q11EdgeS002G028082F04LogP3 q11EdgeS002G028082F04LogP2_exact hBridge19
theorem q11EdgeS002G028082F04LogP4_exact : (q11EdgeS002G028082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G028082F04LogP4 := by
  have hBridge1 : q11EdgeS002G028082F04LogP4 = N3.frac (639022878329543738504806995769115603636635411622253615073211124596512672276995333666241) (2764310397123907265554319602849029426657491810673570977341954269319757616388595447193187890625) := rfl
  have hBridge2 : q11EdgeS002G028082F04LogP3 = N3.frac (127097586979394101125656353605941844181134820006849720566236341969) (12055635409177228768696052992076432083006012190294947306434332758140625) := rfl
  have hBridge3 : q11EdgeS002G028082F04LogY = N3.frac (-70907071783) (478848742105) := rfl
  have hInt4 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70907071783 : Int) * (-70907071783 : Int) * (229296117815540799831025 : Int) = (5027812828839514799089 : Int) * 478848742105 * 478848742105 := rfl
  have hBridge8 : (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) = N3.frac (5027812828839514799089) (229296117815540799831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F04LogY ^ 2) = (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) := pow_two q11EdgeS002G028082F04LogY
  have hBridge10 : (q11EdgeS002G028082F04LogY ^ 2) = N3.frac (5027812828839514799089) (229296117815540799831025) := hBridge9.trans hBridge8
  have hInt11 : (12055635409177228768696052992076432083006012190294947306434332758140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2764310397123907265554319602849029426657491810673570977341954269319757616388595447193187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127097586979394101125656353605941844181134820006849720566236341969 : Int) * (5027812828839514799089 : Int) * (2764310397123907265554319602849029426657491810673570977341954269319757616388595447193187890625 : Int) = (639022878329543738504806995769115603636635411622253615073211124596512672276995333666241 : Int) * 12055635409177228768696052992076432083006012190294947306434332758140625 * 229296117815540799831025 := rfl
  have hBridge15 : (q11EdgeS002G028082F04LogP3 * (q11EdgeS002G028082F04LogY ^ 2)) = N3.frac (639022878329543738504806995769115603636635411622253615073211124596512672276995333666241) (2764310397123907265554319602849029426657491810673570977341954269319757616388595447193187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2764310397123907265554319602849029426657491810673570977341954269319757616388595447193187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2764310397123907265554319602849029426657491810673570977341954269319757616388595447193187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (639022878329543738504806995769115603636635411622253615073211124596512672276995333666241 : Int) * 2764310397123907265554319602849029426657491810673570977341954269319757616388595447193187890625 = (639022878329543738504806995769115603636635411622253615073211124596512672276995333666241 : Int) * 2764310397123907265554319602849029426657491810673570977341954269319757616388595447193187890625 := rfl
  have hBridge19 : (q11EdgeS002G028082F04LogP3 * (q11EdgeS002G028082F04LogY ^ 2)) = q11EdgeS002G028082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F04LogY ^ 2) 3 q11EdgeS002G028082F04LogP3 q11EdgeS002G028082F04LogP4 q11EdgeS002G028082F04LogP3_exact hBridge19
theorem q11EdgeS002G028082F04LogP5_exact : (q11EdgeS002G028082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G028082F04LogP5 := by
  have hBridge1 : q11EdgeS002G028082F04LogP5 = N3.frac (3212887425587232383155647556556002156493069732331651951482464110618243517030558190159931008038952830896854449) (633845642497647816111343018632234606917437744095126429529128030156265255287174358742618730822760494306156076181640625) := rfl
  have hBridge2 : q11EdgeS002G028082F04LogP4 = N3.frac (639022878329543738504806995769115603636635411622253615073211124596512672276995333666241) (2764310397123907265554319602849029426657491810673570977341954269319757616388595447193187890625) := rfl
  have hBridge3 : q11EdgeS002G028082F04LogY = N3.frac (-70907071783) (478848742105) := rfl
  have hInt4 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70907071783 : Int) * (-70907071783 : Int) * (229296117815540799831025 : Int) = (5027812828839514799089 : Int) * 478848742105 * 478848742105 := rfl
  have hBridge8 : (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) = N3.frac (5027812828839514799089) (229296117815540799831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F04LogY ^ 2) = (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) := pow_two q11EdgeS002G028082F04LogY
  have hBridge10 : (q11EdgeS002G028082F04LogY ^ 2) = N3.frac (5027812828839514799089) (229296117815540799831025) := hBridge9.trans hBridge8
  have hInt11 : (2764310397123907265554319602849029426657491810673570977341954269319757616388595447193187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (633845642497647816111343018632234606917437744095126429529128030156265255287174358742618730822760494306156076181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (639022878329543738504806995769115603636635411622253615073211124596512672276995333666241 : Int) * (5027812828839514799089 : Int) * (633845642497647816111343018632234606917437744095126429529128030156265255287174358742618730822760494306156076181640625 : Int) = (3212887425587232383155647556556002156493069732331651951482464110618243517030558190159931008038952830896854449 : Int) * 2764310397123907265554319602849029426657491810673570977341954269319757616388595447193187890625 * 229296117815540799831025 := rfl
  have hBridge15 : (q11EdgeS002G028082F04LogP4 * (q11EdgeS002G028082F04LogY ^ 2)) = N3.frac (3212887425587232383155647556556002156493069732331651951482464110618243517030558190159931008038952830896854449) (633845642497647816111343018632234606917437744095126429529128030156265255287174358742618730822760494306156076181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (633845642497647816111343018632234606917437744095126429529128030156265255287174358742618730822760494306156076181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (633845642497647816111343018632234606917437744095126429529128030156265255287174358742618730822760494306156076181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3212887425587232383155647556556002156493069732331651951482464110618243517030558190159931008038952830896854449 : Int) * 633845642497647816111343018632234606917437744095126429529128030156265255287174358742618730822760494306156076181640625 = (3212887425587232383155647556556002156493069732331651951482464110618243517030558190159931008038952830896854449 : Int) * 633845642497647816111343018632234606917437744095126429529128030156265255287174358742618730822760494306156076181640625 := rfl
  have hBridge19 : (q11EdgeS002G028082F04LogP4 * (q11EdgeS002G028082F04LogY ^ 2)) = q11EdgeS002G028082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F04LogY ^ 2) 4 q11EdgeS002G028082F04LogP4 q11EdgeS002G028082F04LogP5 q11EdgeS002G028082F04LogP4_exact hBridge19
theorem q11EdgeS002G028082F04LogP6_exact : (q11EdgeS002G028082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G028082F04LogP6 := by
  have hBridge1 : q11EdgeS002G028082F04LogP6 = N3.frac (16153796615984648950634415737487591269069325408500936205254040467980291399286404714264550302698856103862042273247392326434310796961) (145338345119007808119802624456087581161523144850003037980763837341545234845743082775098962145419183127046949158468398770606542652207275390625) := rfl
  have hBridge2 : q11EdgeS002G028082F04LogP5 = N3.frac (3212887425587232383155647556556002156493069732331651951482464110618243517030558190159931008038952830896854449) (633845642497647816111343018632234606917437744095126429529128030156265255287174358742618730822760494306156076181640625) := rfl
  have hBridge3 : q11EdgeS002G028082F04LogY = N3.frac (-70907071783) (478848742105) := rfl
  have hInt4 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70907071783 : Int) * (-70907071783 : Int) * (229296117815540799831025 : Int) = (5027812828839514799089 : Int) * 478848742105 * 478848742105 := rfl
  have hBridge8 : (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) = N3.frac (5027812828839514799089) (229296117815540799831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F04LogY ^ 2) = (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) := pow_two q11EdgeS002G028082F04LogY
  have hBridge10 : (q11EdgeS002G028082F04LogY ^ 2) = N3.frac (5027812828839514799089) (229296117815540799831025) := hBridge9.trans hBridge8
  have hInt11 : (633845642497647816111343018632234606917437744095126429529128030156265255287174358742618730822760494306156076181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145338345119007808119802624456087581161523144850003037980763837341545234845743082775098962145419183127046949158468398770606542652207275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3212887425587232383155647556556002156493069732331651951482464110618243517030558190159931008038952830896854449 : Int) * (5027812828839514799089 : Int) * (145338345119007808119802624456087581161523144850003037980763837341545234845743082775098962145419183127046949158468398770606542652207275390625 : Int) = (16153796615984648950634415737487591269069325408500936205254040467980291399286404714264550302698856103862042273247392326434310796961 : Int) * 633845642497647816111343018632234606917437744095126429529128030156265255287174358742618730822760494306156076181640625 * 229296117815540799831025 := rfl
  have hBridge15 : (q11EdgeS002G028082F04LogP5 * (q11EdgeS002G028082F04LogY ^ 2)) = N3.frac (16153796615984648950634415737487591269069325408500936205254040467980291399286404714264550302698856103862042273247392326434310796961) (145338345119007808119802624456087581161523144850003037980763837341545234845743082775098962145419183127046949158468398770606542652207275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145338345119007808119802624456087581161523144850003037980763837341545234845743082775098962145419183127046949158468398770606542652207275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145338345119007808119802624456087581161523144850003037980763837341545234845743082775098962145419183127046949158468398770606542652207275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16153796615984648950634415737487591269069325408500936205254040467980291399286404714264550302698856103862042273247392326434310796961 : Int) * 145338345119007808119802624456087581161523144850003037980763837341545234845743082775098962145419183127046949158468398770606542652207275390625 = (16153796615984648950634415737487591269069325408500936205254040467980291399286404714264550302698856103862042273247392326434310796961 : Int) * 145338345119007808119802624456087581161523144850003037980763837341545234845743082775098962145419183127046949158468398770606542652207275390625 := rfl
  have hBridge19 : (q11EdgeS002G028082F04LogP5 * (q11EdgeS002G028082F04LogY ^ 2)) = q11EdgeS002G028082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F04LogY ^ 2) 5 q11EdgeS002G028082F04LogP5 q11EdgeS002G028082F04LogP6 q11EdgeS002G028082F04LogP5_exact hBridge19
def q11EdgeS002G028082F04LogPositive : QI := ⟨((4244701008371 : Rat) / 1099511627776), ((4244701008447 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G028082F04LogPositive_exact : logPos q11EdgeS002G028082F04LogArgument q11EdgeS002G028082F04LogK = q11EdgeS002G028082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G028082F04LogArgument q11EdgeS002G028082F04LogK q11EdgeS002G028082F04LogDown q11EdgeS002G028082F04LogUp q11EdgeS002G028082F04LogY q11EdgeS002G028082F04LogH0 q11EdgeS002G028082F04LogP6 q11EdgeS002G028082F04LogPositive
    q11EdgeS002G028082F04LogDown_exact q11EdgeS002G028082F04LogUp_exact q11EdgeS002G028082F04LogY_exact q11EdgeS002G028082F04LogH0_exact q11EdgeS002G028082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F04LogDown = N3.frac (203970835161) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G028082F04LogUp = N3.frac (815883340645) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G028082F04LogY = N3.frac (-70907071783) (478848742105) := rfl
  have hBridge7 : q11EdgeS002G028082F04LogH0 = N3.frac (442508480636644582555785187467734587236193504146884958310664912518109758701387797247933543078662299062973475113368321212) (439255030250869936565160711912138582593784356657922615663685724898291821914011830608634780460173022554166160793876953125) := rfl
  have hBridge8 : q11EdgeS002G028082F04LogP6 = N3.frac (16153796615984648950634415737487591269069325408500936205254040467980291399286404714264550302698856103862042273247392326434310796961) (145338345119007808119802624456087581161523144850003037980763837341545234845743082775098962145419183127046949158468398770606542652207275390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (203970835161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203970835160 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G028082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (478848742105 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 478848742104 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-70907071783 : Int) * 1 < (0 : Int) * 478848742105 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70907071782 rfl
  have hBridge16 : q11EdgeS002G028082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G028082F04LogY) = N3.frac (70907071783) (478848742105) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-70907071783) (478848742105))
  have hInt18 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (439255030250869936565160711912138582593784356657922615663685724898291821914011830608634780460173022554166160793876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (210336718698922791706188351266293849555471287377272926292987279095592117986733238561033101174706684900718260323305147190056298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-70907071783 : Int) * (442508480636644582555785187467734587236193504146884958310664912518109758701387797247933543078662299062973475113368321212 : Int) * (210336718698922791706188351266293849555471287377272926292987279095592117986733238561033101174706684900718260323305147190056298828125 : Int) = (-31376980601088822955541129889702768373548648374221479914777279366381023947712113401179473587492230455274073837288571615097485560996 : Int) * 478848742105 * 439255030250869936565160711912138582593784356657922615663685724898291821914011830608634780460173022554166160793876953125 := rfl
  have hBridge22 : (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogH0) = N3.frac (-31376980601088822955541129889702768373548648374221479914777279366381023947712113401179473587492230455274073837288571615097485560996) (210336718698922791706188351266293849555471287377272926292987279095592117986733238561033101174706684900718260323305147190056298828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (210336718698922791706188351266293849555471287377272926292987279095592117986733238561033101174706684900718260323305147190056298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (210336718698922791706188351266293849555471287377272926292987279095592117986733238561033101174706684900718260323305147190056298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-31376980601088822955541129889702768373548648374221479914777279366381023947712113401179473587492230455274073837288571615097485560996 : Int) * (210336718698922791706188351266293849555471287377272926292987279095592117986733238561033101174706684900718260323305147190056298828125 : Int) = (-62753961202177645911082259779405536747097296748442959829554558732762047895424226802358947174984460910548147674577143230194971121992 : Int) * 1 * 210336718698922791706188351266293849555471287377272926292987279095592117986733238561033101174706684900718260323305147190056298828125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogH0)) = N3.frac (-62753961202177645911082259779405536747097296748442959829554558732762047895424226802358947174984460910548147674577143230194971121992) (210336718698922791706188351266293849555471287377272926292987279095592117986733238561033101174706684900718260323305147190056298828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (145338345119007808119802624456087581161523144850003037980763837341545234845743082775098962145419183127046949158468398770606542652207275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69595083739859255443840691861675248048907452737267663642517302698071762962840888900861030640224987928323072007810481059698471396892484322530103759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70907071783 : Int) * (16153796615984648950634415737487591269069325408500936205254040467980291399286404714264550302698856103862042273247392326434310796961 : Int) * (69595083739859255443840691861675248048907452737267663642517302698071762962840888900861030640224987928323072007810481059698471396892484322530103759765625 : Int) = (1145418416217605988368690140088297518187662724343961681928651869213865435278458614050346072365682168388533534998133348208041044114245565251463 : Int) * 478848742105 * 145338345119007808119802624456087581161523144850003037980763837341545234845743082775098962145419183127046949158468398770606542652207275390625 := rfl
  have hBridge32 : ((-q11EdgeS002G028082F04LogY) * q11EdgeS002G028082F04LogP6) = N3.frac (1145418416217605988368690140088297518187662724343961681928651869213865435278458614050346072365682168388533534998133348208041044114245565251463) (69595083739859255443840691861675248048907452737267663642517302698071762962840888900861030640224987928323072007810481059698471396892484322530103759765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (478848742105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-70907071783 : Int) * (-70907071783 : Int) * (229296117815540799831025 : Int) = (5027812828839514799089 : Int) * 478848742105 * 478848742105 := rfl
  have hBridge37 : (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) = N3.frac (5027812828839514799089) (229296117815540799831025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G028082F04LogY ^ 2) = (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogY) := pow_two q11EdgeS002G028082F04LogY
  have hBridge39 : (q11EdgeS002G028082F04LogY ^ 2) = N3.frac (5027812828839514799089) (229296117815540799831025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 229296117815540799831025 - (5027812828839514799089 : Int) * 1) * (229296117815540799831025 : Int) = (224268304986701285031936 : Int) * 1 * 229296117815540799831025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G028082F04LogY ^ 2)) = N3.frac (224268304986701285031936) (229296117815540799831025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (69595083739859255443840691861675248048907452737267663642517302698071762962840888900861030640224987928323072007810481059698471396892484322530103759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (229296117815540799831025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (68069061153062066020952507912987245206131384229174842337674273274205658186175729164629759608541270538888515488141954700928332386621275190067200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (224268304986701285031936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1145418416217605988368690140088297518187662724343961681928651869213865435278458614050346072365682168388533534998133348208041044114245565251463 : Int) * 229296117815540799831025 * (68069061153062066020952507912987245206131384229174842337674273274205658186175729164629759608541270538888515488141954700928332386621275190067200000000000 : Int) = (1145418416217605988368690140088297518187662724343961681928651869213865435278458614050346072365682168388533534998133348208041044114245565251463 : Int) * 69595083739859255443840691861675248048907452737267663642517302698071762962840888900861030640224987928323072007810481059698471396892484322530103759765625 * (224268304986701285031936 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G028082F04LogY) * q11EdgeS002G028082F04LogP6) / ((1 : Rat) - (q11EdgeS002G028082F04LogY ^ 2))) = N3.frac (1145418416217605988368690140088297518187662724343961681928651869213865435278458614050346072365682168388533534998133348208041044114245565251463) (68069061153062066020952507912987245206131384229174842337674273274205658186175729164629759608541270538888515488141954700928332386621275190067200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (68069061153062066020952507912987245206131384229174842337674273274205658186175729164629759608541270538888515488141954700928332386621275190067200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (34034530576531033010476253956493622603065692114587421168837136637102829093087864582314879804270635269444257744070977350464166193310637595033600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1145418416217605988368690140088297518187662724343961681928651869213865435278458614050346072365682168388533534998133348208041044114245565251463 : Int) * (34034530576531033010476253956493622603065692114587421168837136637102829093087864582314879804270635269444257744070977350464166193310637595033600000000000 : Int) = (1145418416217605988368690140088297518187662724343961681928651869213865435278458614050346072365682168388533534998133348208041044114245565251463 : Int) * 1 * 68069061153062066020952507912987245206131384229174842337674273274205658186175729164629759608541270538888515488141954700928332386621275190067200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G028082F04LogY) * q11EdgeS002G028082F04LogP6) / ((1 : Rat) - (q11EdgeS002G028082F04LogY ^ 2)))) = N3.frac (1145418416217605988368690140088297518187662724343961681928651869213865435278458614050346072365682168388533534998133348208041044114245565251463) (34034530576531033010476253956493622603065692114587421168837136637102829093087864582314879804270635269444257744070977350464166193310637595033600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G028082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G028082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G028082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G028082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((815883340645 : Int) * 274877906944 - (203970835161 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G028082F04LogUp - q11EdgeS002G028082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (815883340644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (203970835161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (815883340644 : Int) = (1 : Int) * 1099511627776 * (203970835161 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G028082F04LogUp - q11EdgeS002G028082F04LogDown) / q11EdgeS002G028082F04LogDown) = N3.frac (1) (815883340644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (210336718698922791706188351266293849555471287377272926292987279095592117986733238561033101174706684900718260323305147190056298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (34034530576531033010476253956493622603065692114587421168837136637102829093087864582314879804270635269444257744070977350464166193310637595033600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (524131770878577908361334310930001788087211658564646286000091904211383568033553114567649148985767783149441569258693051197148159376983818963517440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-62753961202177645911082259779405536747097296748442959829554558732762047895424226802358947174984460910548147674577143230194971121992 : Int) * 34034530576531033010476253956493622603065692114587421168837136637102829093087864582314879804270635269444257744070977350464166193310637595033600000000000 - (1145418416217605988368690140088297518187662724343961681928651869213865435278458614050346072365682168388533534998133348208041044114245565251463 : Int) * 210336718698922791706188351266293849555471287377272926292987279095592117986733238561033101174706684900718260323305147190056298828125) * (524131770878577908361334310930001788087211658564646286000091904211383568033553114567649148985767783149441569258693051197148159376983818963517440000000000 : Int) = (-156374716795568287101127706986514501705590563530631508010281670395568707246054631601204965431560202744735411635065537971362392049691025350191656787894047 : Int) * 210336718698922791706188351266293849555471287377272926292987279095592117986733238561033101174706684900718260323305147190056298828125 * 34034530576531033010476253956493622603065692114587421168837136637102829093087864582314879804270635269444257744070977350464166193310637595033600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082F04LogY) * q11EdgeS002G028082F04LogP6) / ((1 : Rat) - (q11EdgeS002G028082F04LogY ^ 2))))) = N3.frac (-156374716795568287101127706986514501705590563530631508010281670395568707246054631601204965431560202744735411635065537971362392049691025350191656787894047) (524131770878577908361334310930001788087211658564646286000091904211383568033553114567649148985767783149441569258693051197148159376983818963517440000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G028082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (524131770878577908361334310930001788087211658564646286000091904211383568033553114567649148985767783149441569258693051197148159376983818963517440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (25592371624930561931705776900878993558945881765851869433598237510321463282888335672248493602820692536593826623959621640485749969579288035328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-156374716795568287101127706986514501705590563530631508010281670395568707246054631601204965431560202744735411635065537971362392049691025350191656787894047 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 524131770878577908361334310930001788087211658564646286000091904211383568033553114567649148985767783149441569258693051197148159376983818963517440000000000) * (25592371624930561931705776900878993558945881765851869433598237510321463282888335672248493602820692536593826623959621640485749969579288035328000000000000000000000 : Int) = (98800197195444183113473087205551614852350077402624755734123299059717928554843636382460781714290366642938529325835275637790836301468750536766971116181428908830781 : Int) * 524131770878577908361334310930001788087211658564646286000091904211383568033553114567649148985767783149441569258693051197148159376983818963517440000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082F04LogY) * q11EdgeS002G028082F04LogP6) / ((1 : Rat) - (q11EdgeS002G028082F04LogY ^ 2))))) + ((q11EdgeS002G028082F04LogK : Rat) * L2.lo)) = N3.frac (98800197195444183113473087205551614852350077402624755734123299059717928554843636382460781714290366642938529325835275637790836301468750536766971116181428908830781) (25592371624930561931705776900878993558945881765851869433598237510321463282888335672248493602820692536593826623959621640485749969579288035328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (210336718698922791706188351266293849555471287377272926292987279095592117986733238561033101174706684900718260323305147190056298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (34034530576531033010476253956493622603065692114587421168837136637102829093087864582314879804270635269444257744070977350464166193310637595033600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (291184317154765504645185728294445437826228699202581270000051057895213093351973952537582860547648768416356427365940583998415644098324343868620800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-62753961202177645911082259779405536747097296748442959829554558732762047895424226802358947174984460910548147674577143230194971121992 : Int) * 34034530576531033010476253956493622603065692114587421168837136637102829093087864582314879804270635269444257744070977350464166193310637595033600000000000 + (1145418416217605988368690140088297518187662724343961681928651869213865435278458614050346072365682168388533534998133348208041044114245565251463 : Int) * 210336718698922791706188351266293849555471287377272926292987279095592117986733238561033101174706684900718260323305147190056298828125) * (291184317154765504645185728294445437826228699202581270000051057895213093351973952537582860547648768416356427365940583998415644098324343868620800000000000 : Int) = (-86874842644605222156458579191532691883817222205806386722493139217870127596815320108126911177116413175484667138165947274122158291601867328596051876749437 : Int) * 210336718698922791706188351266293849555471287377272926292987279095592117986733238561033101174706684900718260323305147190056298828125 * 34034530576531033010476253956493622603065692114587421168837136637102829093087864582314879804270635269444257744070977350464166193310637595033600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082F04LogY) * q11EdgeS002G028082F04LogP6) / ((1 : Rat) - (q11EdgeS002G028082F04LogY ^ 2))))) = N3.frac (-86874842644605222156458579191532691883817222205806386722493139217870127596815320108126911177116413175484667138165947274122158291601867328596051876749437) (291184317154765504645185728294445437826228699202581270000051057895213093351973952537582860547648768416356427365940583998415644098324343868620800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (291184317154765504645185728294445437826228699202581270000051057895213093351973952537582860547648768416356427365940583998415644098324343868620800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (815883340644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2620658854392889541806671554650008940436058292823231430000459521056917840167765572838245744928838915747207846293465255985740796884919094817587200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-86874842644605222156458579191532691883817222205806386722493139217870127596815320108126911177116413175484667138165947274122158291601867328596051876749437 : Int) * 815883340644 + (1 : Int) * 291184317154765504645185728294445437826228699202581270000051057895213093351973952537582860547648768416356427365940583998415644098324343868620800000000000) * (2620658854392889541806671554650008940436058292823231430000459521056917840167765572838245744928838915747207846293465255985740796884919094817587200000000000 : Int) = (-781873583798234948464270056952035652698337605111042570930340813557828130138948218379334582384284862509961739731347171920437700201982110491175666890744933 : Int) * 291184317154765504645185728294445437826228699202581270000051057895213093351973952537582860547648768416356427365940583998415644098324343868620800000000000 * 815883340644 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082F04LogY) * q11EdgeS002G028082F04LogP6) / ((1 : Rat) - (q11EdgeS002G028082F04LogY ^ 2))))) + ((q11EdgeS002G028082F04LogUp - q11EdgeS002G028082F04LogDown) / q11EdgeS002G028082F04LogDown)) = N3.frac (-781873583798234948464270056952035652698337605111042570930340813557828130138948218379334582384284862509961739731347171920437700201982110491175666890744933) (2620658854392889541806671554650008940436058292823231430000459521056917840167765572838245744928838915747207846293465255985740796884919094817587200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G028082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2620658854392889541806671554650008940436058292823231430000459521056917840167765572838245744928838915747207846293465255985740796884919094817587200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (25592371624930561931705776900878993558945881765851869433598237510321463282888335672248493602820692536593826623959621640485749969579288035328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-781873583798234948464270056952035652698337605111042570930340813557828130138948218379334582384284862509961739731347171920437700201982110491175666890744933 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 2620658854392889541806671554650008940436058292823231430000459521056917840167765572838245744928838915747207846293465255985740796884919094817587200000000000) * (25592371624930561931705776900878993558945881765851869433598237510321463282888335672248493602820692536593826623959621640485749969579288035328000000000000000000000 : Int) = (98800197197198152713640005478079878456651398124011621190799899530196002721555820921064607415604065321168458944131697038482804144478846316021825235615362664386499 : Int) * 2620658854392889541806671554650008940436058292823231430000459521056917840167765572838245744928838915747207846293465255985740796884919094817587200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082F04LogY) * q11EdgeS002G028082F04LogP6) / ((1 : Rat) - (q11EdgeS002G028082F04LogY ^ 2))))) + ((q11EdgeS002G028082F04LogUp - q11EdgeS002G028082F04LogDown) / q11EdgeS002G028082F04LogDown)) + ((q11EdgeS002G028082F04LogK : Rat) * L2.hi)) = N3.frac (98800197197198152713640005478079878456651398124011621190799899530196002721555820921064607415604065321168458944131697038482804144478846316021825235615362664386499) (25592371624930561931705776900878993558945881765851869433598237510321463282888335672248493602820692536593826623959621640485749969579288035328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (25592371624930561931705776900878993558945881765851869433598237510321463282888335672248493602820692536593826623959621640485749969579288035328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4244701008371 : Int) * 25592371624930561931705776900878993558945881765851869433598237510321463282888335672248493602820692536593826623959621640485749969579288035328000000000000000000000 ≤ (98800197195444183113473087205551614852350077402624755734123299059717928554843636382460781714290366642938529325835275637790836301468750536766971116181428908830781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4499752078228982897031874383653144630367013530427030487838139506627470647399242382080408308825266581703201191542868314870864084509076615130512890155518243373056 rfl
  have hInt115 : (98800197195444183113473087205551614852350077402624755734123299059717928554843636382460781714290366642938529325835275637790836301468750536766971116181428908830781 : Int) * 1099511627776 < ((4244701008371 : Int)+1) * 25592371624930561931705776900878993558945881765851869433598237510321463282888335672248493602820692536593826623959621640485749969579288035328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21092619546701579034673902517225848928578868235424838945760098003693992635489093290168085293995425954890625432416753325614885885070211420197487109844481756626943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082F04LogY) * q11EdgeS002G028082F04LogP6) / ((1 : Rat) - (q11EdgeS002G028082F04LogY ^ 2))))) + ((q11EdgeS002G028082F04LogK : Rat) * L2.lo))) = N3.frac (4244701008371) 1099511627776 := root129_rdn_cert (4244701008371 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (25592371624930561931705776900878993558945881765851869433598237510321463282888335672248493602820692536593826623959621640485749969579288035328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4244701008447 : Int)-1) * 25592371624930561931705776900878993558945881765851869433598237510321463282888335672248493602820692536593826623959621640485749969579288035328000000000000000000000 < (98800197197198152713640005478079878456651398124011621190799899530196002721555820921064607415604065321168458944131697038482804144478846316021825235615362664386499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13581850357585029152207705349890529268136895588331413473325086191886540563965974195853003405042895352178850745038741115117650216234299173754132152175899887796223 rfl
  have hInt119 : (98800197197198152713640005478079878456651398124011621190799899530196002721555820921064607415604065321168458944131697038482804144478846316021825235615362664386499 : Int) * 1099511627776 ≤ (4244701008447 : Int) * 25592371624930561931705776900878993558945881765851869433598237510321463282888335672248493602820692536593826623959621640485749969579288035328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12010521267345532779498071550988464290808986177520455960273151318434922718922361476395490197777797184414975878920880525368099753344988861573867847824100112203776 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082F04LogY) * q11EdgeS002G028082F04LogP6) / ((1 : Rat) - (q11EdgeS002G028082F04LogY ^ 2))))) + ((q11EdgeS002G028082F04LogUp - q11EdgeS002G028082F04LogDown) / q11EdgeS002G028082F04LogDown)) + ((q11EdgeS002G028082F04LogK : Rat) * L2.hi))) = N3.frac (4244701008447) 1099511627776 := root129_rup_cert (4244701008447 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G028082F04LogPositive.lo = N3.frac (4244701008371) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G028082F04LogPositive.hi = N3.frac (4244701008447) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4244701008371 : Int) * 1099511627776 = (4244701008371 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082F04LogY) * q11EdgeS002G028082F04LogP6) / ((1 : Rat) - (q11EdgeS002G028082F04LogY ^ 2))))) + ((q11EdgeS002G028082F04LogK : Rat) * L2.lo))) = q11EdgeS002G028082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4244701008447 : Int) * 1099511627776 = (4244701008447 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G028082F04LogY * q11EdgeS002G028082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082F04LogY) * q11EdgeS002G028082F04LogP6) / ((1 : Rat) - (q11EdgeS002G028082F04LogY ^ 2))))) + ((q11EdgeS002G028082F04LogUp - q11EdgeS002G028082F04LogDown) / q11EdgeS002G028082F04LogDown)) + ((q11EdgeS002G028082F04LogK : Rat) * L2.hi))) = q11EdgeS002G028082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G028082F04LogValue : QI := ⟨((4244701008371 : Rat) / 1099511627776), ((4244701008447 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G028082F04LogValue_exact : logI q11EdgeS002G028082F04LogArgument = q11EdgeS002G028082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G028082F04LogArgument q11EdgeS002G028082F04LogK q11EdgeS002G028082F04LogPositive q11EdgeS002G028082F04LogValue q11EdgeS002G028082F04LogK_exact q11EdgeS002G028082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F04LogArgument = N3.frac (293907371433500237029658685958092477124361) (6188740401847984058415342056634025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6188740401847984058415342056634025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6188740401847984058415342056634024999999 rfl
  have hInt7 : (0 : Int) * 6188740401847984058415342056634025000000 < (293907371433500237029658685958092477124361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293907371433500237029658685958092477124360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G028082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082F04LogPositive.lo = N3.frac (4244701008371) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G028082F04LogPositive.hi = N3.frac (4244701008447) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G028082F04LogValue.lo = N3.frac (4244701008371) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G028082F04LogValue.hi = N3.frac (4244701008447) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4244701008371 : Int) * 1099511627776 = (4244701008371 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G028082F04LogPositive.lo = q11EdgeS002G028082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4244701008447 : Int) * 1099511627776 = (4244701008447 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G028082F04LogPositive.hi = q11EdgeS002G028082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G028082F04AtanMagnitude : Rat := ((541926823913208601981 : Rat) / 14922766393750000000)
def q11EdgeS002G028082F04AtanReduced : Rat := ((14922766393750000000 : Rat) / 541926823913208601981)
def q11EdgeS002G028082F04AtanRatio : Rat := ((14922766393750000000 : Rat) / 541926823913208601981)
def q11EdgeS002G028082F04AtanDown : Rat := ((15138349353 : Rat) / 549755813888)
def q11EdgeS002G028082F04AtanUp : Rat := ((30276698707 : Rat) / 1099511627776)
def q11EdgeS002G028082F04AtanIndex : Nat := 0
theorem q11EdgeS002G028082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G028082F04AtanArgument = q11EdgeS002G028082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G028082F04AtanArgument = N3.frac (541926823913208601981) (14922766393750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt5 : (0 : Int) * 14922766393750000000 ≤ (541926823913208601981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 541926823913208601981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G028082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G028082F04AtanMagnitude = N3.frac (541926823913208601981) (14922766393750000000) := rfl
  have hInt8 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (541926823913208601981 : Int) * 14922766393750000000 = (541926823913208601981 : Int) * 14922766393750000000 := rfl
  have hBridge11 : q11EdgeS002G028082F04AtanArgument = q11EdgeS002G028082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G028082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G028082F04AtanMagnitude = q11EdgeS002G028082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G028082F04AtanMagnitude = N3.frac (541926823913208601981) (14922766393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt5 : (1 : Int) * 14922766393750000000 < (541926823913208601981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 527004057519458601980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G028082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (541926823913208601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (541926823913208601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14922766393750000000 * (541926823913208601981 : Int) = (14922766393750000000 : Int) * 1 * (541926823913208601981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G028082F04AtanMagnitude) = N3.frac (14922766393750000000) (541926823913208601981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G028082F04AtanReduced = N3.frac (14922766393750000000) (541926823913208601981) := rfl
  have hInt14 : (541926823913208601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (541926823913208601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14922766393750000000 : Int) * 541926823913208601981 = (14922766393750000000 : Int) * 541926823913208601981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G028082F04AtanMagnitude) = q11EdgeS002G028082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G028082F04AtanIndex_exact : atIdx q11EdgeS002G028082F04AtanReduced = q11EdgeS002G028082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G028082F04AtanReduced = N3.frac (14922766393750000000) (541926823913208601981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (541926823913208601981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 541926823913208601980 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (14922766393750000000 : Int) * 8 < (1 : Int) * 541926823913208601981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 422544692763208601980 rfl
  have hBridge13 : q11EdgeS002G028082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G028082F04AtanIndex]
theorem q11EdgeS002G028082F04AtanRatio_exact : (q11EdgeS002G028082F04AtanReduced - (q11EdgeS002G028082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G028082F04AtanReduced * ((q11EdgeS002G028082F04AtanIndex : Rat) / 4)) = q11EdgeS002G028082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G028082F04AtanReduced = N3.frac (14922766393750000000) (541926823913208601981) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G028082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G028082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G028082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G028082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (541926823913208601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (541926823913208601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14922766393750000000 : Int) * 1 - (0 : Int) * 541926823913208601981) * (541926823913208601981 : Int) = (14922766393750000000 : Int) * 541926823913208601981 * 1 := rfl
  have hBridge16 : (q11EdgeS002G028082F04AtanReduced - ((q11EdgeS002G028082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (14922766393750000000) (541926823913208601981) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (541926823913208601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14922766393750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 541926823913208601981 * 1 := rfl
  have hBridge22 : (q11EdgeS002G028082F04AtanReduced * ((q11EdgeS002G028082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G028082F04AtanReduced * ((q11EdgeS002G028082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (541926823913208601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (541926823913208601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14922766393750000000 : Int) * 1 * (541926823913208601981 : Int) = (14922766393750000000 : Int) * 541926823913208601981 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082F04AtanReduced - ((q11EdgeS002G028082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082F04AtanReduced * ((q11EdgeS002G028082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14922766393750000000) (541926823913208601981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G028082F04AtanRatio = N3.frac (14922766393750000000) (541926823913208601981) := rfl
  have hInt35 : (541926823913208601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (541926823913208601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14922766393750000000 : Int) * 541926823913208601981 = (14922766393750000000 : Int) * 541926823913208601981 := rfl
  have hBridge38 : ((q11EdgeS002G028082F04AtanReduced - ((q11EdgeS002G028082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082F04AtanReduced * ((q11EdgeS002G028082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G028082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G028082F04AtanDown_exact : rdn q11EdgeS002G028082F04AtanRatio = q11EdgeS002G028082F04AtanDown := by
  have hBridge1 : q11EdgeS002G028082F04AtanRatio = N3.frac (14922766393750000000) (541926823913208601981) := rfl
  have hInt2 : 0 < (541926823913208601981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30276698706 : Int) * 541926823913208601981 ≤ (14922766393750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193319116893788263414 rfl
  have hInt4 : (14922766393750000000 : Int) * 1099511627776 < ((30276698706 : Int)+1) * 541926823913208601981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348607707019420338566 rfl
  have hBridge5 : (rdn q11EdgeS002G028082F04AtanRatio) = N3.frac (30276698706) 1099511627776 := root129_rdn_cert (30276698706 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082F04AtanDown = N3.frac (15138349353) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30276698706 : Int) * 549755813888 = (15138349353 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G028082F04AtanRatio) = q11EdgeS002G028082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G028082F04AtanUp_exact : rup q11EdgeS002G028082F04AtanRatio = q11EdgeS002G028082F04AtanUp := by
  have hBridge1 : q11EdgeS002G028082F04AtanRatio = N3.frac (14922766393750000000) (541926823913208601981) := rfl
  have hInt2 : 0 < (541926823913208601981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30276698707 : Int)-1) * 541926823913208601981 < (14922766393750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193319116893788263413 rfl
  have hInt4 : (14922766393750000000 : Int) * 1099511627776 ≤ (30276698707 : Int) * 541926823913208601981 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 348607707019420338567 rfl
  have hBridge5 : (rup q11EdgeS002G028082F04AtanRatio) = N3.frac (30276698707) 1099511627776 := root129_rup_cert (30276698707 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082F04AtanUp = N3.frac (30276698707) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30276698707 : Int) * 1099511627776 = (30276698707 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G028082F04AtanRatio) = q11EdgeS002G028082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G028082F04AtanH0 : Rat := ((970620155215727155872094737234475626425403562431349963313993097650405530718727223874544454191851827821848953995471984493 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G028082F04AtanH1 : Rat := ((3210863580691893162256577368580783865288091173414560868848195308162815749655511141741673181012649 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G028082F04AtanH2 : Rat := ((2124587225411921998865934904927705418883949557985868041467931865898681293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G028082F04AtanH3 : Rat := ((1004190166114097337490657761903845234075567558375 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G028082F04AtanH4 : Rat := ((3322483477350028950774503 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G028082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082F04AtanP1 : Rat := ((229169621133475518609 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G028082F04AtanP2 : Rat := ((52518715250460709042621668445941505294881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G028082F04AtanP3 : Rat := ((12035694076364963521422521069785856837400265510613360947940529 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G028082F04AtanP4 : Rat := ((2758215451558974256545307290006577243789174194312064432319146307680378958764804161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G028082F04AtanP5 : Rat := ((632099190038268227353436047419809497705285914649254011527801448463883069134290859050376642445796132049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G028082F04AtanP6 : Rat := ((144857931899846672361615470237182766448794931803004722652987978431366077897120413330973308133752756232168084326126520799841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G028082F04AtanH6_exact : hsum (-q11EdgeS002G028082F04AtanDown ^ 2) 6 0 = q11EdgeS002G028082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G028082F04AtanDown = N3.frac (15138349353) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15138349353 : Int) * (15138349353 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (229169621133475518609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F04AtanDown ^ 2) = (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) := pow_two q11EdgeS002G028082F04AtanDown
  have hBridge8 : (q11EdgeS002G028082F04AtanDown ^ 2) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F04AtanDown ^ 2)) = N3.frac (-229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G028082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G028082F04AtanH5_exact : hsum (-q11EdgeS002G028082F04AtanDown ^ 2) 5 1 = q11EdgeS002G028082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G028082F04AtanDown = N3.frac (15138349353) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15138349353 : Int) * (15138349353 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (229169621133475518609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F04AtanDown ^ 2) = (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) := pow_two q11EdgeS002G028082F04AtanDown
  have hBridge8 : (q11EdgeS002G028082F04AtanDown ^ 2) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F04AtanDown ^ 2)) = N3.frac (-229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-229169621133475518609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F04AtanDown ^ 2)) * q11EdgeS002G028082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082F04AtanDown ^ 2)) * q11EdgeS002G028082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082F04AtanDown ^ 2)) * q11EdgeS002G028082F04AtanH6)) = q11EdgeS002G028082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F04AtanDown ^ 2) 5 0 q11EdgeS002G028082F04AtanH6 q11EdgeS002G028082F04AtanH5 q11EdgeS002G028082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d5cf145bedaa6cbc : q11EdgeS002G028082F04AtanH4 = N3.frac (3322483477350028950774503) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G028082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F04AtanH4_exact : hsum (-q11EdgeS002G028082F04AtanDown ^ 2) 4 2 = q11EdgeS002G028082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G028082F04AtanDown = N3.frac (15138349353) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15138349353 : Int) * (15138349353 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (229169621133475518609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F04AtanDown ^ 2) = (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) := pow_two q11EdgeS002G028082F04AtanDown
  have hBridge8 : (q11EdgeS002G028082F04AtanDown ^ 2) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F04AtanDown ^ 2)) = N3.frac (-229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F04AtanH4 = N3.frac (3322483477350028950774503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d5cf145bedaa6cbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-229169621133475518609 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-229169621133475518609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F04AtanDown ^ 2)) * q11EdgeS002G028082F04AtanH5) = N3.frac (-229169621133475518609) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-229169621133475518609 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322483477350028950774503 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082F04AtanDown ^ 2)) * q11EdgeS002G028082F04AtanH5)) = N3.frac (3322483477350028950774503) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322483477350028950774503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322483477350028950774503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082F04AtanDown ^ 2)) * q11EdgeS002G028082F04AtanH5)) = q11EdgeS002G028082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F04AtanDown ^ 2) 4 1 q11EdgeS002G028082F04AtanH5 q11EdgeS002G028082F04AtanH4 q11EdgeS002G028082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f88669c37e947f9b : q11EdgeS002G028082F04AtanH3 = N3.frac (1004190166114097337490657761903845234075567558375) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G028082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F04AtanH3_exact : hsum (-q11EdgeS002G028082F04AtanDown ^ 2) 3 3 = q11EdgeS002G028082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G028082F04AtanDown = N3.frac (15138349353) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15138349353 : Int) * (15138349353 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (229169621133475518609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F04AtanDown ^ 2) = (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) := pow_two q11EdgeS002G028082F04AtanDown
  have hBridge8 : (q11EdgeS002G028082F04AtanDown ^ 2) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F04AtanDown ^ 2)) = N3.frac (-229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F04AtanH3 = N3.frac (1004190166114097337490657761903845234075567558375) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f88669c37e947f9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F04AtanH4 = N3.frac (3322483477350028950774503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d5cf145bedaa6cbc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-229169621133475518609 : Int) * (3322483477350028950774503 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-84601364414059824910794369799905991126580703 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F04AtanDown ^ 2)) * q11EdgeS002G028082F04AtanH4) = N3.frac (-84601364414059824910794369799905991126580703) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-84601364414059824910794369799905991126580703 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004190166114097337490657761903845234075567558375 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082F04AtanDown ^ 2)) * q11EdgeS002G028082F04AtanH4)) = N3.frac (1004190166114097337490657761903845234075567558375) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004190166114097337490657761903845234075567558375 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004190166114097337490657761903845234075567558375 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082F04AtanDown ^ 2)) * q11EdgeS002G028082F04AtanH4)) = q11EdgeS002G028082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F04AtanDown ^ 2) 3 2 q11EdgeS002G028082F04AtanH4 q11EdgeS002G028082F04AtanH3 q11EdgeS002G028082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5a5d1286da10f247 : q11EdgeS002G028082F04AtanH2 = N3.frac (2124587225411921998865934904927705418883949557985868041467931865898681293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G028082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F04AtanH2_exact : hsum (-q11EdgeS002G028082F04AtanDown ^ 2) 2 4 = q11EdgeS002G028082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G028082F04AtanDown = N3.frac (15138349353) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15138349353 : Int) * (15138349353 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (229169621133475518609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F04AtanDown ^ 2) = (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) := pow_two q11EdgeS002G028082F04AtanDown
  have hBridge8 : (q11EdgeS002G028082F04AtanDown ^ 2) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F04AtanDown ^ 2)) = N3.frac (-229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F04AtanH2 = N3.frac (2124587225411921998865934904927705418883949557985868041467931865898681293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5a5d1286da10f247
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F04AtanH3 = N3.frac (1004190166114097337490657761903845234075567558375) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f88669c37e947f9b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-229169621133475518609 : Int) * (1004190166114097337490657761903845234075567558375 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-230129879914329532793980130723684094198401088522203504425119006300375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F04AtanDown ^ 2)) * q11EdgeS002G028082F04AtanH3) = N3.frac (-230129879914329532793980130723684094198401088522203504425119006300375) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-230129879914329532793980130723684094198401088522203504425119006300375 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124587225411921998865934904927705418883949557985868041467931865898681293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082F04AtanDown ^ 2)) * q11EdgeS002G028082F04AtanH3)) = N3.frac (2124587225411921998865934904927705418883949557985868041467931865898681293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124587225411921998865934904927705418883949557985868041467931865898681293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124587225411921998865934904927705418883949557985868041467931865898681293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082F04AtanDown ^ 2)) * q11EdgeS002G028082F04AtanH3)) = q11EdgeS002G028082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F04AtanDown ^ 2) 2 3 q11EdgeS002G028082F04AtanH3 q11EdgeS002G028082F04AtanH2 q11EdgeS002G028082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0ed277c6c7fc4d45 : q11EdgeS002G028082F04AtanH1 = N3.frac (3210863580691893162256577368580783865288091173414560868848195308162815749655511141741673181012649) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G028082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F04AtanH1_exact : hsum (-q11EdgeS002G028082F04AtanDown ^ 2) 1 5 = q11EdgeS002G028082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G028082F04AtanDown = N3.frac (15138349353) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15138349353 : Int) * (15138349353 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (229169621133475518609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F04AtanDown ^ 2) = (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) := pow_two q11EdgeS002G028082F04AtanDown
  have hBridge8 : (q11EdgeS002G028082F04AtanDown ^ 2) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F04AtanDown ^ 2)) = N3.frac (-229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F04AtanH1 = N3.frac (3210863580691893162256577368580783865288091173414560868848195308162815749655511141741673181012649) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0ed277c6c7fc4d45
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F04AtanH2 = N3.frac (2124587225411921998865934904927705418883949557985868041467931865898681293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5a5d1286da10f247
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-229169621133475518609 : Int) * (2124587225411921998865934904927705418883949557985868041467931865898681293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-486890849512672115103581404423039854544141553624653651657578283689794939760103480432381681437 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F04AtanDown ^ 2)) * q11EdgeS002G028082F04AtanH2) = N3.frac (-486890849512672115103581404423039854544141553624653651657578283689794939760103480432381681437) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-486890849512672115103581404423039854544141553624653651657578283689794939760103480432381681437 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3210863580691893162256577368580783865288091173414560868848195308162815749655511141741673181012649 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082F04AtanDown ^ 2)) * q11EdgeS002G028082F04AtanH2)) = N3.frac (3210863580691893162256577368580783865288091173414560868848195308162815749655511141741673181012649) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3210863580691893162256577368580783865288091173414560868848195308162815749655511141741673181012649 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3210863580691893162256577368580783865288091173414560868848195308162815749655511141741673181012649 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082F04AtanDown ^ 2)) * q11EdgeS002G028082F04AtanH2)) = q11EdgeS002G028082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F04AtanDown ^ 2) 1 4 q11EdgeS002G028082F04AtanH2 q11EdgeS002G028082F04AtanH1 q11EdgeS002G028082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c9542b4caa7a51ce : q11EdgeS002G028082F04AtanH0 = N3.frac (970620155215727155872094737234475626425403562431349963313993097650405530718727223874544454191851827821848953995471984493) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G028082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F04AtanH0_exact : hsum (-q11EdgeS002G028082F04AtanDown ^ 2) 0 6 = q11EdgeS002G028082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G028082F04AtanDown = N3.frac (15138349353) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15138349353 : Int) * (15138349353 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (229169621133475518609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F04AtanDown ^ 2) = (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) := pow_two q11EdgeS002G028082F04AtanDown
  have hBridge8 : (q11EdgeS002G028082F04AtanDown ^ 2) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F04AtanDown ^ 2)) = N3.frac (-229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F04AtanH0 = N3.frac (970620155215727155872094737234475626425403562431349963313993097650405530718727223874544454191851827821848953995471984493) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c9542b4caa7a51ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F04AtanH1 = N3.frac (3210863580691893162256577368580783865288091173414560868848195308162815749655511141741673181012649) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0ed277c6c7fc4d45
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-229169621133475518609 : Int) * (3210863580691893162256577368580783865288091173414560868848195308162815749655511141741673181012649 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-245277463432811918460810833063017731761213192918642584252851830209053730964045590703066328512493567626359685687961747 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F04AtanDown ^ 2)) * q11EdgeS002G028082F04AtanH1) = N3.frac (-245277463432811918460810833063017731761213192918642584252851830209053730964045590703066328512493567626359685687961747) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-245277463432811918460810833063017731761213192918642584252851830209053730964045590703066328512493567626359685687961747 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970620155215727155872094737234475626425403562431349963313993097650405530718727223874544454191851827821848953995471984493 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082F04AtanDown ^ 2)) * q11EdgeS002G028082F04AtanH1)) = N3.frac (970620155215727155872094737234475626425403562431349963313993097650405530718727223874544454191851827821848953995471984493) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970620155215727155872094737234475626425403562431349963313993097650405530718727223874544454191851827821848953995471984493 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970620155215727155872094737234475626425403562431349963313993097650405530718727223874544454191851827821848953995471984493 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082F04AtanDown ^ 2)) * q11EdgeS002G028082F04AtanH1)) = q11EdgeS002G028082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F04AtanDown ^ 2) 0 5 q11EdgeS002G028082F04AtanH1 q11EdgeS002G028082F04AtanH0 q11EdgeS002G028082F04AtanH1_exact hBridge33
theorem q11EdgeS002G028082F04AtanP0_exact : (q11EdgeS002G028082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G028082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G028082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_640a5af4bf9b85c9 : q11EdgeS002G028082F04AtanP1 = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G028082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F04AtanP1_exact : (q11EdgeS002G028082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G028082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G028082F04AtanP1 = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_640a5af4bf9b85c9
  have hBridge2 : q11EdgeS002G028082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082F04AtanDown = N3.frac (15138349353) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15138349353 : Int) * (15138349353 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (229169621133475518609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F04AtanDown ^ 2) = (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) := pow_two q11EdgeS002G028082F04AtanDown
  have hBridge10 : (q11EdgeS002G028082F04AtanDown ^ 2) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (229169621133475518609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (229169621133475518609 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F04AtanP0 * (q11EdgeS002G028082F04AtanDown ^ 2)) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (229169621133475518609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (229169621133475518609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F04AtanP0 * (q11EdgeS002G028082F04AtanDown ^ 2)) = q11EdgeS002G028082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F04AtanDown ^ 2) 0 q11EdgeS002G028082F04AtanP0 q11EdgeS002G028082F04AtanP1 q11EdgeS002G028082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a7c89f19517d5cf9 : q11EdgeS002G028082F04AtanP2 = N3.frac (52518715250460709042621668445941505294881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G028082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F04AtanP2_exact : (q11EdgeS002G028082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G028082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G028082F04AtanP2 = N3.frac (52518715250460709042621668445941505294881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a7c89f19517d5cf9
  have hBridge2 : q11EdgeS002G028082F04AtanP1 = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_640a5af4bf9b85c9
  have hBridge3 : q11EdgeS002G028082F04AtanDown = N3.frac (15138349353) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15138349353 : Int) * (15138349353 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (229169621133475518609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F04AtanDown ^ 2) = (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) := pow_two q11EdgeS002G028082F04AtanDown
  have hBridge10 : (q11EdgeS002G028082F04AtanDown ^ 2) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (229169621133475518609 : Int) * (229169621133475518609 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (52518715250460709042621668445941505294881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F04AtanP1 * (q11EdgeS002G028082F04AtanDown ^ 2)) = N3.frac (52518715250460709042621668445941505294881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52518715250460709042621668445941505294881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (52518715250460709042621668445941505294881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F04AtanP1 * (q11EdgeS002G028082F04AtanDown ^ 2)) = q11EdgeS002G028082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F04AtanDown ^ 2) 1 q11EdgeS002G028082F04AtanP1 q11EdgeS002G028082F04AtanP2 q11EdgeS002G028082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c2c83f85293abb3a : q11EdgeS002G028082F04AtanP3 = N3.frac (12035694076364963521422521069785856837400265510613360947940529) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G028082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F04AtanP3_exact : (q11EdgeS002G028082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G028082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G028082F04AtanP3 = N3.frac (12035694076364963521422521069785856837400265510613360947940529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c2c83f85293abb3a
  have hBridge2 : q11EdgeS002G028082F04AtanP2 = N3.frac (52518715250460709042621668445941505294881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a7c89f19517d5cf9
  have hBridge3 : q11EdgeS002G028082F04AtanDown = N3.frac (15138349353) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15138349353 : Int) * (15138349353 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (229169621133475518609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F04AtanDown ^ 2) = (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) := pow_two q11EdgeS002G028082F04AtanDown
  have hBridge10 : (q11EdgeS002G028082F04AtanDown ^ 2) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52518715250460709042621668445941505294881 : Int) * (229169621133475518609 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (12035694076364963521422521069785856837400265510613360947940529 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F04AtanP2 * (q11EdgeS002G028082F04AtanDown ^ 2)) = N3.frac (12035694076364963521422521069785856837400265510613360947940529) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12035694076364963521422521069785856837400265510613360947940529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (12035694076364963521422521069785856837400265510613360947940529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F04AtanP2 * (q11EdgeS002G028082F04AtanDown ^ 2)) = q11EdgeS002G028082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F04AtanDown ^ 2) 2 q11EdgeS002G028082F04AtanP2 q11EdgeS002G028082F04AtanP3 q11EdgeS002G028082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_33a621bc73921598 : q11EdgeS002G028082F04AtanP4 = N3.frac (2758215451558974256545307290006577243789174194312064432319146307680378958764804161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G028082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F04AtanP4_exact : (q11EdgeS002G028082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G028082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G028082F04AtanP4 = N3.frac (2758215451558974256545307290006577243789174194312064432319146307680378958764804161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_33a621bc73921598
  have hBridge2 : q11EdgeS002G028082F04AtanP3 = N3.frac (12035694076364963521422521069785856837400265510613360947940529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c2c83f85293abb3a
  have hBridge3 : q11EdgeS002G028082F04AtanDown = N3.frac (15138349353) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15138349353 : Int) * (15138349353 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (229169621133475518609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F04AtanDown ^ 2) = (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) := pow_two q11EdgeS002G028082F04AtanDown
  have hBridge10 : (q11EdgeS002G028082F04AtanDown ^ 2) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12035694076364963521422521069785856837400265510613360947940529 : Int) * (229169621133475518609 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2758215451558974256545307290006577243789174194312064432319146307680378958764804161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F04AtanP3 * (q11EdgeS002G028082F04AtanDown ^ 2)) = N3.frac (2758215451558974256545307290006577243789174194312064432319146307680378958764804161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2758215451558974256545307290006577243789174194312064432319146307680378958764804161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2758215451558974256545307290006577243789174194312064432319146307680378958764804161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F04AtanP3 * (q11EdgeS002G028082F04AtanDown ^ 2)) = q11EdgeS002G028082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F04AtanDown ^ 2) 3 q11EdgeS002G028082F04AtanP3 q11EdgeS002G028082F04AtanP4 q11EdgeS002G028082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2b002b192edcd058 : q11EdgeS002G028082F04AtanP5 = N3.frac (632099190038268227353436047419809497705285914649254011527801448463883069134290859050376642445796132049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G028082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F04AtanP5_exact : (q11EdgeS002G028082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G028082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G028082F04AtanP5 = N3.frac (632099190038268227353436047419809497705285914649254011527801448463883069134290859050376642445796132049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2b002b192edcd058
  have hBridge2 : q11EdgeS002G028082F04AtanP4 = N3.frac (2758215451558974256545307290006577243789174194312064432319146307680378958764804161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_33a621bc73921598
  have hBridge3 : q11EdgeS002G028082F04AtanDown = N3.frac (15138349353) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15138349353 : Int) * (15138349353 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (229169621133475518609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F04AtanDown ^ 2) = (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) := pow_two q11EdgeS002G028082F04AtanDown
  have hBridge10 : (q11EdgeS002G028082F04AtanDown ^ 2) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2758215451558974256545307290006577243789174194312064432319146307680378958764804161 : Int) * (229169621133475518609 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (632099190038268227353436047419809497705285914649254011527801448463883069134290859050376642445796132049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F04AtanP4 * (q11EdgeS002G028082F04AtanDown ^ 2)) = N3.frac (632099190038268227353436047419809497705285914649254011527801448463883069134290859050376642445796132049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (632099190038268227353436047419809497705285914649254011527801448463883069134290859050376642445796132049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (632099190038268227353436047419809497705285914649254011527801448463883069134290859050376642445796132049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F04AtanP4 * (q11EdgeS002G028082F04AtanDown ^ 2)) = q11EdgeS002G028082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F04AtanDown ^ 2) 4 q11EdgeS002G028082F04AtanP4 q11EdgeS002G028082F04AtanP5 q11EdgeS002G028082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_083710e4901eb00f : q11EdgeS002G028082F04AtanP6 = N3.frac (144857931899846672361615470237182766448794931803004722652987978431366077897120413330973308133752756232168084326126520799841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G028082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F04AtanP6_exact : (q11EdgeS002G028082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G028082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G028082F04AtanP6 = N3.frac (144857931899846672361615470237182766448794931803004722652987978431366077897120413330973308133752756232168084326126520799841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_083710e4901eb00f
  have hBridge2 : q11EdgeS002G028082F04AtanP5 = N3.frac (632099190038268227353436047419809497705285914649254011527801448463883069134290859050376642445796132049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2b002b192edcd058
  have hBridge3 : q11EdgeS002G028082F04AtanDown = N3.frac (15138349353) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15138349353 : Int) * (15138349353 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (229169621133475518609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F04AtanDown ^ 2) = (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanDown) := pow_two q11EdgeS002G028082F04AtanDown
  have hBridge10 : (q11EdgeS002G028082F04AtanDown ^ 2) = N3.frac (229169621133475518609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (632099190038268227353436047419809497705285914649254011527801448463883069134290859050376642445796132049 : Int) * (229169621133475518609 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (144857931899846672361615470237182766448794931803004722652987978431366077897120413330973308133752756232168084326126520799841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F04AtanP5 * (q11EdgeS002G028082F04AtanDown ^ 2)) = N3.frac (144857931899846672361615470237182766448794931803004722652987978431366077897120413330973308133752756232168084326126520799841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (144857931899846672361615470237182766448794931803004722652987978431366077897120413330973308133752756232168084326126520799841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (144857931899846672361615470237182766448794931803004722652987978431366077897120413330973308133752756232168084326126520799841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F04AtanP5 * (q11EdgeS002G028082F04AtanDown ^ 2)) = q11EdgeS002G028082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F04AtanDown ^ 2) 5 q11EdgeS002G028082F04AtanP5 q11EdgeS002G028082F04AtanP6 q11EdgeS002G028082F04AtanP5_exact hBridge19
def q11EdgeS002G028082F04AtanSeries : QI := ⟨((57731234292891053300932956416506823426769096205000976481111996759440459501210926787799300258967409083248976358921159243245957227766676628818830911678676983 : Rat) / (5005 * 2 ^ 507)), ((57731234294798322772144390303728385137797368434786403895820625923327779141923711793525219534528559276978312721202154722762417664260407139860978645643853833 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G028082F04AtanShifted : QI := ⟨((57731234292891053300932956416506823426769096205000976481111996759440459501210926787799300258967409083248976358921159243245957227766676628818830911678676983 : Rat) / (5005 * 2 ^ 507)), ((57731234294798322772144390303728385137797368434786403895820625923327779141923711793525219534528559276978312721202154722762417664260407139860978645643853833 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G028082F04AtanPositive : QI := ⟨((61728109367744130379181120832091764998180596427747489842380896133488549010126547726943309862868200464058222289162598860719959760899254306925337092763757587023121933952219 : Rat) / (95462799072265625 * 2 ^ 507)), ((61728109367780508657564314013748306504929835805087112206789178927788103163080375850341355499087312931403105771561954399578415050035971739529151646027096762076306861693733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G028082F04AtanValue : QI := ⟨((1696839776515 : Rat) / 1099511627776), ((1696839776517 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4544957be3d58eb0 : q11EdgeS002G028082F04AtanSeries.lo = N3.frac (57731234292891053300932956416506823426769096205000976481111996759440459501210926787799300258967409083248976358921159243245957227766676628818830911678676983) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f382310201b07bb0 : q11EdgeS002G028082F04AtanSeries.hi = N3.frac (57731234294798322772144390303728385137797368434786403895820625923327779141923711793525219534528559276978312721202154722762417664260407139860978645643853833) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F04AtanSeries_exact : atser q11EdgeS002G028082F04AtanRatio = q11EdgeS002G028082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G028082F04AtanRatio q11EdgeS002G028082F04AtanDown q11EdgeS002G028082F04AtanUp q11EdgeS002G028082F04AtanH0 q11EdgeS002G028082F04AtanP6 q11EdgeS002G028082F04AtanSeries
    q11EdgeS002G028082F04AtanDown_exact q11EdgeS002G028082F04AtanUp_exact q11EdgeS002G028082F04AtanH0_exact q11EdgeS002G028082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F04AtanDown = N3.frac (15138349353) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G028082F04AtanUp = N3.frac (30276698707) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G028082F04AtanH0 = N3.frac (970620155215727155872094737234475626425403562431349963313993097650405530718727223874544454191851827821848953995471984493) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c9542b4caa7a51ce
  have hBridge7 : q11EdgeS002G028082F04AtanP6 = N3.frac (144857931899846672361615470237182766448794931803004722652987978431366077897120413330973308133752756232168084326126520799841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_083710e4901eb00f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (15138349353 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15138349353 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G028082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (15138349353 : Int) * (970620155215727155872094737234475626425403562431349963313993097650405530718727223874544454191851827821848953995471984493 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (14693586998718762765520855516168229108591277722096521824050961145662482386143465894524696191284958255578754511981080081379232583029 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanH0) = N3.frac (14693586998718762765520855516168229108591277722096521824050961145662482386143465894524696191284958255578754511981080081379232583029) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15138349353 : Int) * (144857931899846672361615470237182766448794931803004722652987978431366077897120413330973308133752756232168084326126520799841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2192909979652961933344664535899846489012864863489695666629805006803248620240020409712032354046865674769208437145666857146414044852873 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanP6) = N3.frac (2192909979652961933344664535899846489012864863489695666629805006803248620240020409712032354046865674769208437145666857146414044852873) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2192909979652961933344664535899846489012864863489695666629805006803248620240020409712032354046865674769208437145666857146414044852873 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2192909979652961933344664535899846489012864863489695666629805006803248620240020409712032354046865674769208437145666857146414044852873 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanP6) / (13 : Rat)) = N3.frac (2192909979652961933344664535899846489012864863489695666629805006803248620240020409712032354046865674769208437145666857146414044852873) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((14693586998718762765520855516168229108591277722096521824050961145662482386143465894524696191284958255578754511981080081379232583029 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2192909979652961933344664535899846489012864863489695666629805006803248620240020409712032354046865674769208437145666857146414044852873 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (57731234292891053300932956416506823426769096205000976481111996759440459501210926787799300258967409083248976358921159243245957227766676628818830911678676983 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanH0) - ((q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanP6) / (13 : Rat))) = N3.frac (57731234292891053300932956416506823426769096205000976481111996759440459501210926787799300258967409083248976358921159243245957227766676628818830911678676983) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((14693586998718762765520855516168229108591277722096521824050961145662482386143465894524696191284958255578754511981080081379232583029 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2192909979652961933344664535899846489012864863489695666629805006803248620240020409712032354046865674769208437145666857146414044852873 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (57731234292891053302621497100839604115444487897643858277651902704327525164515876643037801696552224798727241271537245812818247724368840108821569726215389193 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanH0) + ((q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanP6) / (13 : Rat))) = N3.frac (57731234292891053302621497100839604115444487897643858277651902704327525164515876643037801696552224798727241271537245812818247724368840108821569726215389193) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30276698707 : Int) * 549755813888 - (15138349353 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G028082F04AtanUp - q11EdgeS002G028082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((57731234292891053302621497100839604115444487897643858277651902704327525164515876643037801696552224798727241271537245812818247724368840108821569726215389193 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (57731234294798322772144390303728385137797368434786403895820625923327779141923711793525219534528559276978312721202154722762417664260407139860978645643853833 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanH0) + ((q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G028082F04AtanUp - q11EdgeS002G028082F04AtanDown)) = N3.frac (57731234294798322772144390303728385137797368434786403895820625923327779141923711793525219534528559276978312721202154722762417664260407139860978645643853833) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G028082F04AtanSeries.lo = N3.frac (57731234292891053300932956416506823426769096205000976481111996759440459501210926787799300258967409083248976358921159243245957227766676628818830911678676983) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4544957be3d58eb0
  have hBridge52 : q11EdgeS002G028082F04AtanSeries.hi = N3.frac (57731234294798322772144390303728385137797368434786403895820625923327779141923711793525219534528559276978312721202154722762417664260407139860978645643853833) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f382310201b07bb0
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (57731234292891053300932956416506823426769096205000976481111996759440459501210926787799300258967409083248976358921159243245957227766676628818830911678676983 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (57731234292891053300932956416506823426769096205000976481111996759440459501210926787799300258967409083248976358921159243245957227766676628818830911678676983 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanH0) - ((q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanP6) / (13 : Rat))) = q11EdgeS002G028082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (57731234294798322772144390303728385137797368434786403895820625923327779141923711793525219534528559276978312721202154722762417664260407139860978645643853833 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (57731234294798322772144390303728385137797368434786403895820625923327779141923711793525219534528559276978312721202154722762417664260407139860978645643853833 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanH0) + ((q11EdgeS002G028082F04AtanDown * q11EdgeS002G028082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G028082F04AtanUp - q11EdgeS002G028082F04AtanDown)) = q11EdgeS002G028082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_252940b0e3a1dc5f : q11EdgeS002G028082F04AtanShifted.lo = N3.frac (57731234292891053300932956416506823426769096205000976481111996759440459501210926787799300258967409083248976358921159243245957227766676628818830911678676983) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4eb132afa4c8af5 : q11EdgeS002G028082F04AtanShifted.hi = N3.frac (57731234294798322772144390303728385137797368434786403895820625923327779141923711793525219534528559276978312721202154722762417664260407139860978645643853833) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F04AtanShifted_exact : atanS q11EdgeS002G028082F04AtanReduced = q11EdgeS002G028082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G028082F04AtanReduced q11EdgeS002G028082F04AtanRatio q11EdgeS002G028082F04AtanIndex q11EdgeS002G028082F04AtanSeries q11EdgeS002G028082F04AtanShifted
    q11EdgeS002G028082F04AtanIndex_exact q11EdgeS002G028082F04AtanRatio_exact q11EdgeS002G028082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F04AtanSeries.lo = N3.frac (57731234292891053300932956416506823426769096205000976481111996759440459501210926787799300258967409083248976358921159243245957227766676628818830911678676983) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4544957be3d58eb0
  have hBridge5 : q11EdgeS002G028082F04AtanSeries.hi = N3.frac (57731234294798322772144390303728385137797368434786403895820625923327779141923711793525219534528559276978312721202154722762417664260407139860978645643853833) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f382310201b07bb0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (57731234292891053300932956416506823426769096205000976481111996759440459501210926787799300258967409083248976358921159243245957227766676628818830911678676983 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (57731234292891053300932956416506823426769096205000976481111996759440459501210926787799300258967409083248976358921159243245957227766676628818830911678676983 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G028082F04AtanSeries.lo) = N3.frac (57731234292891053300932956416506823426769096205000976481111996759440459501210926787799300258967409083248976358921159243245957227766676628818830911678676983) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (57731234294798322772144390303728385137797368434786403895820625923327779141923711793525219534528559276978312721202154722762417664260407139860978645643853833 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (57731234294798322772144390303728385137797368434786403895820625923327779141923711793525219534528559276978312721202154722762417664260407139860978645643853833 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G028082F04AtanSeries.hi) = N3.frac (57731234294798322772144390303728385137797368434786403895820625923327779141923711793525219534528559276978312721202154722762417664260407139860978645643853833) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G028082F04AtanShifted.lo = N3.frac (57731234292891053300932956416506823426769096205000976481111996759440459501210926787799300258967409083248976358921159243245957227766676628818830911678676983) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_252940b0e3a1dc5f
  have hBridge17 : q11EdgeS002G028082F04AtanShifted.hi = N3.frac (57731234294798322772144390303728385137797368434786403895820625923327779141923711793525219534528559276978312721202154722762417664260407139860978645643853833) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e4eb132afa4c8af5
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (57731234292891053300932956416506823426769096205000976481111996759440459501210926787799300258967409083248976358921159243245957227766676628818830911678676983 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (57731234292891053300932956416506823426769096205000976481111996759440459501210926787799300258967409083248976358921159243245957227766676628818830911678676983 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G028082F04AtanSeries.lo) = q11EdgeS002G028082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (57731234294798322772144390303728385137797368434786403895820625923327779141923711793525219534528559276978312721202154722762417664260407139860978645643853833 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (57731234294798322772144390303728385137797368434786403895820625923327779141923711793525219534528559276978312721202154722762417664260407139860978645643853833 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G028082F04AtanSeries.hi) = q11EdgeS002G028082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G028082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ec8f7716fd2f21b5 : q11EdgeS002G028082F04AtanPositive.lo = N3.frac (61728109367744130379181120832091764998180596427747489842380896133488549010126547726943309862868200464058222289162598860719959760899254306925337092763757587023121933952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e523d9aa34b6335 : q11EdgeS002G028082F04AtanPositive.hi = N3.frac (61728109367780508657564314013748306504929835805087112206789178927788103163080375850341355499087312931403105771561954399578415050035971739529151646027096762076306861693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F04AtanPositive_exact : atanP q11EdgeS002G028082F04AtanMagnitude = q11EdgeS002G028082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G028082F04AtanMagnitude q11EdgeS002G028082F04AtanReduced q11EdgeS002G028082F04AtanShifted q11EdgeS002G028082F04AtanPositive
    q11EdgeS002G028082F04AtanReduced_exact q11EdgeS002G028082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F04AtanMagnitude = N3.frac (541926823913208601981) (14922766393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt7 : (1 : Int) * 14922766393750000000 < (541926823913208601981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 527004057519458601980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G028082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G028082F04AtanShifted.lo = N3.frac (57731234292891053300932956416506823426769096205000976481111996759440459501210926787799300258967409083248976358921159243245957227766676628818830911678676983) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_252940b0e3a1dc5f
  have hBridge24 : q11EdgeS002G028082F04AtanShifted.hi = N3.frac (57731234294798322772144390303728385137797368434786403895820625923327779141923711793525219534528559276978312721202154722762417664260407139860978645643853833) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e4eb132afa4c8af5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (57731234294798322772144390303728385137797368434786403895820625923327779141923711793525219534528559276978312721202154722762417664260407139860978645643853833 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61728109367744130379181120832091764998180596427747489842380896133488549010126547726943309862868200464058222289162598860719959760899254306925337092763757587023121933952219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082F04AtanShifted.hi) = N3.frac (61728109367744130379181120832091764998180596427747489842380896133488549010126547726943309862868200464058222289162598860719959760899254306925337092763757587023121933952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (57731234292891053300932956416506823426769096205000976481111996759440459501210926787799300258967409083248976358921159243245957227766676628818830911678676983 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61728109367780508657564314013748306504929835805087112206789178927788103163080375850341355499087312931403105771561954399578415050035971739529151646027096762076306861693733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082F04AtanShifted.lo) = N3.frac (61728109367780508657564314013748306504929835805087112206789178927788103163080375850341355499087312931403105771561954399578415050035971739529151646027096762076306861693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G028082F04AtanPositive.lo = N3.frac (61728109367744130379181120832091764998180596427747489842380896133488549010126547726943309862868200464058222289162598860719959760899254306925337092763757587023121933952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec8f7716fd2f21b5
  have hBridge46 : q11EdgeS002G028082F04AtanPositive.hi = N3.frac (61728109367780508657564314013748306504929835805087112206789178927788103163080375850341355499087312931403105771561954399578415050035971739529151646027096762076306861693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e523d9aa34b6335
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61728109367744130379181120832091764998180596427747489842380896133488549010126547726943309862868200464058222289162598860719959760899254306925337092763757587023121933952219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61728109367744130379181120832091764998180596427747489842380896133488549010126547726943309862868200464058222289162598860719959760899254306925337092763757587023121933952219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082F04AtanShifted.hi) = q11EdgeS002G028082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61728109367780508657564314013748306504929835805087112206789178927788103163080375850341355499087312931403105771561954399578415050035971739529151646027096762076306861693733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61728109367780508657564314013748306504929835805087112206789178927788103163080375850341355499087312931403105771561954399578415050035971739529151646027096762076306861693733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082F04AtanShifted.lo) = q11EdgeS002G028082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G028082F04AtanValue_exact : atanI q11EdgeS002G028082F04AtanArgument = q11EdgeS002G028082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G028082F04AtanArgument q11EdgeS002G028082F04AtanMagnitude q11EdgeS002G028082F04AtanPositive q11EdgeS002G028082F04AtanValue
    q11EdgeS002G028082F04AtanMagnitude_exact q11EdgeS002G028082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F04AtanArgument = N3.frac (541926823913208601981) (14922766393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt7 : (0 : Int) * 14922766393750000000 ≤ (541926823913208601981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 541926823913208601981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G028082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082F04AtanPositive.lo = N3.frac (61728109367744130379181120832091764998180596427747489842380896133488549010126547726943309862868200464058222289162598860719959760899254306925337092763757587023121933952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec8f7716fd2f21b5
  have hBridge10 : q11EdgeS002G028082F04AtanPositive.hi = N3.frac (61728109367780508657564314013748306504929835805087112206789178927788103163080375850341355499087312931403105771561954399578415050035971739529151646027096762076306861693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e523d9aa34b6335
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1696839776515 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61728109367744130379181120832091764998180596427747489842380896133488549010126547726943309862868200464058222289162598860719959760899254306925337092763757587023121933952219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9956370845519692673323077471527828129920108869706924959855176929064107747364636278801863148875145366480747833632584476805042405030643145901377921070771749133473697234944 rfl
  have hInt13 : (61728109367744130379181120832091764998180596427747489842380896133488549010126547726943309862868200464058222289162598860719959760899254306925337092763757587023121933952219 : Int) * 1099511627776 < ((1696839776515 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30041968979969052588923051514366053112375529412630817401873029363223855267785256658675594888456764561595882669439774301029753417752941796071056845982028250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G028082F04AtanPositive.lo) = N3.frac (1696839776515) 1099511627776 := root129_rdn_cert (1696839776515 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1696839776517 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61728109367780508657564314013748306504929835805087112206789178927788103163080375850341355499087312931403105771561954399578415050035971739529151646027096762076306861693733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9956371100824156054925364729997824916189344859054044815363531102100583260127293197734296283931717956374971954182021518599160713822771769341252301934343023354471207927807 rfl
  have hInt17 : (61728109367780508657564314013748306504929835805087112206789178927788103163080375850341355499087312931403105771561954399578415050035971739529151646027096762076306861693733 : Int) * 1099511627776 ≤ (1696839776517 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30041968724664589207320764255896056326106293423283697546364675190187379755022599739743161753400191971701658548890337259235635108960813172631182465118456976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G028082F04AtanPositive.hi) = N3.frac (1696839776517) 1099511627776 := root129_rup_cert (1696839776517 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G028082F04AtanValue.lo = N3.frac (1696839776515) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G028082F04AtanValue.hi = N3.frac (1696839776517) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1696839776515 : Int) * 1099511627776 = (1696839776515 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G028082F04AtanPositive.lo) = q11EdgeS002G028082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1696839776517 : Int) * 1099511627776 = (1696839776517 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G028082F04AtanPositive.hi) = q11EdgeS002G028082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G028082F04 : EV := ⟨⟨((1841985723615 : Rat) / 274877906944), ((7367942894723 : Rat) / 1099511627776)⟩, ⟨((4244701008371 : Rat) / 2199023255552), ((4244701008447 : Rat) / 2199023255552)⟩, ⟨((1696839776515 : Rat) / 1099511627776), ((1696839776517 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G028082F04AtU_exact : edge q11EdgeS002G028082F04U q11EdgeS002G028082Y = q11EdgeS002G028082F04 := by
  refine q11Edge082_exact q11EdgeS002G028082F04U q11EdgeS002G028082Y q11EdgeS002G028082F04LogArgument q11EdgeS002G028082F04AtanArgument q11EdgeS002G028082F04LogValue q11EdgeS002G028082F04AtanValue q11EdgeS002G028082F04
    q11EdgeS002G028082F04LogArgument_exact q11EdgeS002G028082F04AtanArgument_exact q11EdgeS002G028082F04LogValue_exact q11EdgeS002G028082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F04U = N3.frac (541926823913208601981) (78668547729368845000) := rfl
  have hBridge5 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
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
  have hInt17 : 0 < (78668547729368845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78668547729368844999 rfl
  have hInt18 : (0 : Int) * 78668547729368845000 ≤ (541926823913208601981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 541926823913208601981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G028082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15733709545873769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15733709545873768 rfl
  have hInt22 : (0 : Int) * 15733709545873769 ≤ (2984553278750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2984553278750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G028082F04LogValue.lo = N3.frac (4244701008371) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G028082F04LogValue.hi = N3.frac (4244701008447) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4244701008371 : Int) * (2199023255552 : Int) = (4244701008371 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F04LogValue.lo) = N3.frac (4244701008371) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4244701008447 : Int) * (2199023255552 : Int) = (4244701008447 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F04LogValue.hi) = N3.frac (4244701008447) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G028082F04AtanValue.lo = N3.frac (1696839776515) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G028082F04AtanValue.hi = N3.frac (1696839776517) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4244701008371 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2045677752819 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F04LogValue.lo) - (1 : Rat)) = N3.frac (2045677752819) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (541926823913208601981 : Int) * (2045677752819 : Int) * (172993965937384574974102077440000 : Int) = (1108607647335110484792472671734439 : Int) * 78668547729368845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F04LogValue.lo) - (1 : Rat))) = N3.frac (1108607647335110484792472671734439) (172993965937384574974102077440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1081212287108653593588137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2984553278750000 : Int) * (1696839776515 : Int) * (1081212287108653593588137984 : Int) = (316519294906953781159765625 : Int) * 15733709545873769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G028082Y * q11EdgeS002G028082F04AtanValue.lo) = N3.frac (316519294906953781159765625) (1081212287108653593588137984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1081212287108653593588137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1108607647335110484792472671734439 : Int) * 1081212287108653593588137984 + (316519294906953781159765625 : Int) * 172993965937384574974102077440000) * (172993965937384574974102077440000 : Int) = (1159250734520223089778035171734439 : Int) * 172993965937384574974102077440000 * 1081212287108653593588137984 := rfl
  have hBridge57 : ((q11EdgeS002G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F04AtanValue.lo)) = N3.frac (1159250734520223089778035171734439) (172993965937384574974102077440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4244701008447 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2045677752895 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F04LogValue.hi) - (1 : Rat)) = N3.frac (2045677752895) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (34598793187476914994820415488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (541926823913208601981 : Int) * (2045677752895 : Int) * (34598793187476914994820415488000 : Int) = (221721529475259384681975305096999 : Int) * 78668547729368845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F04LogValue.hi) - (1 : Rat))) = N3.frac (221721529475259384681975305096999) (34598793187476914994820415488000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1081212287108653593588137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2984553278750000 : Int) * (1696839776517 : Int) * (1081212287108653593588137984 : Int) = (316519294907326850319609375 : Int) * 15733709545873769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G028082Y * q11EdgeS002G028082F04AtanValue.hi) = N3.frac (316519294907326850319609375) (1081212287108653593588137984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34598793187476914994820415488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081212287108653593588137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34598793187476914994820415488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((221721529475259384681975305096999 : Int) * 1081212287108653593588137984 + (316519294907326850319609375 : Int) * 34598793187476914994820415488000) * (34598793187476914994820415488000 : Int) = (231850146912293843892202805096999 : Int) * 34598793187476914994820415488000 * 1081212287108653593588137984 := rfl
  have hBridge77 : ((q11EdgeS002G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F04AtanValue.hi)) = N3.frac (231850146912293843892202805096999) (34598793187476914994820415488000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172993965937384574974102077440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7367942894460 : Int) * 172993965937384574974102077440000 ≤ (1159250734520223089778035171734439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46171375665098211940063105777664 rfl
  have hInt80 : (1159250734520223089778035171734439 : Int) * 1099511627776 < ((7367942894460 : Int)+1) * 172993965937384574974102077440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126822590272286363034038971662335 rfl
  have hBridge81 : (rdn ((q11EdgeS002G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F04AtanValue.lo))) = N3.frac (7367942894460) 1099511627776 := root129_rdn_cert (7367942894460 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34598793187476914994820415488000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7367942894723 : Int)-1) * 34598793187476914994820415488000 < (231850146912293843892202805096999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14470297452481979317157808308223 rfl
  have hInt84 : (231850146912293843892202805096999 : Int) * 1099511627776 ≤ (7367942894723 : Int) * 34598793187476914994820415488000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20128495734994935677662607179776 rfl
  have hBridge85 : (rup ((q11EdgeS002G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F04AtanValue.hi))) = N3.frac (7367942894723) 1099511627776 := root129_rup_cert (7367942894723 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G028082F04.g.lo = N3.frac (1841985723615) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7367942894460 : Int) * 274877906944 = (1841985723615 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F04AtanValue.lo))) = q11EdgeS002G028082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G028082F04.g.hi = N3.frac (7367942894723) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7367942894723 : Int) * 1099511627776 = (7367942894723 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F04AtanValue.hi))) = q11EdgeS002G028082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G028082F04.l.lo = N3.frac (4244701008371) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4244701008371 : Int) * 2199023255552 = (4244701008371 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F04LogValue.lo) = q11EdgeS002G028082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G028082F04.l.hi = N3.frac (4244701008447) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4244701008447 : Int) * 2199023255552 = (4244701008447 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F04LogValue.hi) = q11EdgeS002G028082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G028082F04.a.lo = N3.frac (1696839776515) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1696839776515 : Int) * 1099511627776 = (1696839776515 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G028082F04AtanValue.lo = q11EdgeS002G028082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G028082F04.a.hi = N3.frac (1696839776517) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1696839776517 : Int) * 1099511627776 = (1696839776517 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G028082F04AtanValue.hi = q11EdgeS002G028082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G028082F04_exact : edge (q11EdgeS002G028082X + frequencyEdge 4) q11EdgeS002G028082Y = q11EdgeS002G028082F04 := by
  rw [q11EdgeS002G028082F04U_exact]
  exact q11EdgeS002G028082F04AtU_exact

end Li2Lean.P0.Q11Data
end
