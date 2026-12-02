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
def q11EdgeS002G028082F01U : Rat := ((305921180725102066981 : Rat) / 78668547729368845000)
def q11EdgeS002G028082F01LogArgument : Rat := ((93810457773082994808345185200118610454361 : Rat) / 6188740401847984058415342056634025000000)
def q11EdgeS002G028082F01AtanArgument : Rat := ((305921180725102066981 : Rat) / 14922766393750000000)
theorem q11EdgeS002G028082F01U_exact : q11EdgeS002G028082X + frequencyEdge 1 = q11EdgeS002G028082F01U := by
  have hBridge1 : q11EdgeS002G028082X = N3.frac (187918359131048799481) (78668547729368845000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187918359131048799481 : Int) * 2 + (3 : Int) * 78668547729368845000) * (78668547729368845000 : Int) = (305921180725102066981 : Int) * 78668547729368845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G028082X + frequencyEdge 1) = N3.frac (305921180725102066981) (78668547729368845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G028082F01U = N3.frac (305921180725102066981) (78668547729368845000) := rfl
  have hInt9 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (305921180725102066981 : Int) * 78668547729368845000 = (305921180725102066981 : Int) * 78668547729368845000 := rfl
  have hBridge12 : (q11EdgeS002G028082X + frequencyEdge 1) = q11EdgeS002G028082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G028082F01LogArgument_exact : q11EdgeS002G028082F01U ^ 2 + q11EdgeS002G028082Y ^ 2 = q11EdgeS002G028082F01LogArgument := by
  have hBridge1 : q11EdgeS002G028082F01U = N3.frac (305921180725102066981) (78668547729368845000) := rfl
  have hInt2 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (305921180725102066981 : Int) * (305921180725102066981 : Int) * (6188740401847984058415342056634025000000 : Int) = (93587768816240560428306122700118610454361 : Int) * 78668547729368845000 * 78668547729368845000 := rfl
  have hBridge6 : (q11EdgeS002G028082F01U * q11EdgeS002G028082F01U) = N3.frac (93587768816240560428306122700118610454361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F01U ^ 2) = (q11EdgeS002G028082F01U * q11EdgeS002G028082F01U) := pow_two q11EdgeS002G028082F01U
  have hBridge8 : (q11EdgeS002G028082F01U ^ 2) = N3.frac (93587768816240560428306122700118610454361) (6188740401847984058415342056634025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((93587768816240560428306122700118610454361 : Int) * 247549616073919362336613682265361 + (8907558273697375201562500000000 : Int) * 6188740401847984058415342056634025000000) * (6188740401847984058415342056634025000000 : Int) = (93810457773082994808345185200118610454361 : Int) * 6188740401847984058415342056634025000000 * 247549616073919362336613682265361 := rfl
  have hBridge21 : ((q11EdgeS002G028082F01U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = N3.frac (93810457773082994808345185200118610454361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G028082F01LogArgument = N3.frac (93810457773082994808345185200118610454361) (6188740401847984058415342056634025000000) := rfl
  have hInt23 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93810457773082994808345185200118610454361 : Int) * 6188740401847984058415342056634025000000 = (93810457773082994808345185200118610454361 : Int) * 6188740401847984058415342056634025000000 := rfl
  have hBridge26 : ((q11EdgeS002G028082F01U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = q11EdgeS002G028082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G028082F01AtanArgument_exact : q11EdgeS002G028082F01U / q11EdgeS002G028082Y = q11EdgeS002G028082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G028082F01U = N3.frac (305921180725102066981) (78668547729368845000) := rfl
  have hBridge2 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2984553278750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (305921180725102066981 : Int) * 15733709545873769 * (14922766393750000000 : Int) = (305921180725102066981 : Int) * 78668547729368845000 * (2984553278750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G028082F01U / q11EdgeS002G028082Y) = N3.frac (305921180725102066981) (14922766393750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G028082F01AtanArgument = N3.frac (305921180725102066981) (14922766393750000000) := rfl
  have hInt10 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (305921180725102066981 : Int) * 14922766393750000000 = (305921180725102066981 : Int) * 14922766393750000000 := rfl
  have hBridge13 : (q11EdgeS002G028082F01U / q11EdgeS002G028082Y) = q11EdgeS002G028082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G028082F01LogK : Int := 4
def q11EdgeS002G028082F01LogDown : Rat := ((520833412935 : Rat) / 549755813888)
def q11EdgeS002G028082F01LogUp : Rat := ((1041666825871 : Rat) / 1099511627776)
def q11EdgeS002G028082F01LogY : Rat := ((-28922400953 : Rat) / 1070589226823)
theorem q11EdgeS002G028082F01LogK_exact : logRed q11EdgeS002G028082F01LogArgument = q11EdgeS002G028082F01LogK := by
  have hBridge1 : q11EdgeS002G028082F01LogArgument = N3.frac (93810457773082994808345185200118610454361) (6188740401847984058415342056634025000000) := rfl
  have hInt2 : (6188740401847984058415342056634025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2456879366007577714481279955490241259241 : Int) * 93810457773082994808345185200118610454361 + (-37241985129896577046709037372131107143832 : Int) * 6188740401847984058415342056634025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G028082F01LogArgument.num = (93810457773082994808345185200118610454361 : Int) ∧ q11EdgeS002G028082F01LogArgument.den = (6188740401847984058415342056634025000000 : Nat) := N3.canonical hInt2 (2456879366007577714481279955490241259241) (-37241985129896577046709037372131107143832) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 93810457773082994808345185200118610454361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (93810457773082994808345185200118610454361 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 93810457773082994808345185200118610454361 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6188740401847984058415342056634025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6188740401847984058415342056634025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6188740401847984058415342056634025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99019846429567744934645472906144400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93810457773082994808345185200118610454361 : Int) * 1 * (99019846429567744934645472906144400000000 : Int) = (93810457773082994808345185200118610454361 : Int) * 6188740401847984058415342056634025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G028082F01LogArgument / pow2z (4 : Int)) = N3.frac (93810457773082994808345185200118610454361) (99019846429567744934645472906144400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (99019846429567744934645472906144400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99019846429567744934645472906144399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (93810457773082994808345185200118610454361 : Int) * 3 ≤ (4 : Int) * 99019846429567744934645472906144400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114648012399021995313546336024221768636917 rfl
  have hBridge42 : (q11EdgeS002G028082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (99019846429567744934645472906144400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99019846429567744934645472906144399999999 rfl
  have hInt45 : (2 : Int) * 99019846429567744934645472906144400000000 ≤ (93810457773082994808345185200118610454361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83391680460113494555744609788067031363083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G028082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G028082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G028082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 93810457773082994808345185200118610454361 : Int) - (Nat.log2 6188740401847984058415342056634025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G028082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G028082F01LogDown_exact : rdn (q11EdgeS002G028082F01LogArgument / pow2z q11EdgeS002G028082F01LogK) = q11EdgeS002G028082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G028082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G028082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F01LogArgument = N3.frac (93810457773082994808345185200118610454361) (6188740401847984058415342056634025000000) := rfl
  have hInt10 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99019846429567744934645472906144400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93810457773082994808345185200118610454361 : Int) * 1 * (99019846429567744934645472906144400000000 : Int) = (93810457773082994808345185200118610454361 : Int) * 6188740401847984058415342056634025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F01LogArgument / pow2z q11EdgeS002G028082F01LogK) = N3.frac (93810457773082994808345185200118610454361) (99019846429567744934645472906144400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (99019846429567744934645472906144400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1041666825870 : Int) * 99019846429567744934645472906144400000000 ≤ (93810457773082994808345185200118610454361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71510277462651372366076121070086067931136 rfl
  have hInt18 : (93810457773082994808345185200118610454361 : Int) * 1099511627776 < ((1041666825870 : Int)+1) * 99019846429567744934645472906144400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27509568966916372568569351836058332068863 rfl
  have hBridge19 : (rdn (q11EdgeS002G028082F01LogArgument / pow2z q11EdgeS002G028082F01LogK)) = N3.frac (1041666825870) 1099511627776 := root129_rdn_cert (1041666825870 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082F01LogDown = N3.frac (520833412935) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1041666825870 : Int) * 549755813888 = (520833412935 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G028082F01LogArgument / pow2z q11EdgeS002G028082F01LogK)) = q11EdgeS002G028082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082F01LogUp_exact : rup (q11EdgeS002G028082F01LogArgument / pow2z q11EdgeS002G028082F01LogK) = q11EdgeS002G028082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G028082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G028082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F01LogArgument = N3.frac (93810457773082994808345185200118610454361) (6188740401847984058415342056634025000000) := rfl
  have hInt10 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99019846429567744934645472906144400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93810457773082994808345185200118610454361 : Int) * 1 * (99019846429567744934645472906144400000000 : Int) = (93810457773082994808345185200118610454361 : Int) * 6188740401847984058415342056634025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F01LogArgument / pow2z q11EdgeS002G028082F01LogK) = N3.frac (93810457773082994808345185200118610454361) (99019846429567744934645472906144400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (99019846429567744934645472906144400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1041666825871 : Int)-1) * 99019846429567744934645472906144400000000 < (93810457773082994808345185200118610454361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71510277462651372366076121070086067931135 rfl
  have hInt18 : (93810457773082994808345185200118610454361 : Int) * 1099511627776 ≤ (1041666825871 : Int) * 99019846429567744934645472906144400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27509568966916372568569351836058332068864 rfl
  have hBridge19 : (rup (q11EdgeS002G028082F01LogArgument / pow2z q11EdgeS002G028082F01LogK)) = N3.frac (1041666825871) 1099511627776 := root129_rup_cert (1041666825871 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082F01LogUp = N3.frac (1041666825871) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1041666825871 : Int) * 1099511627776 = (1041666825871 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G028082F01LogArgument / pow2z q11EdgeS002G028082F01LogK)) = q11EdgeS002G028082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082F01LogY_exact : logCoordinate q11EdgeS002G028082F01LogDown = q11EdgeS002G028082F01LogY := by
  have hBridge1 : q11EdgeS002G028082F01LogDown = N3.frac (520833412935) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((520833412935 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-28922400953 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G028082F01LogDown - (1 : Rat)) = N3.frac (-28922400953) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((520833412935 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1070589226823 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G028082F01LogDown + (1 : Rat)) = N3.frac (1070589226823) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-28922400953 : Int) * 549755813888 * (1070589226823 : Int) = (-28922400953 : Int) * 549755813888 * (1070589226823 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G028082F01LogDown - (1 : Rat)) / (q11EdgeS002G028082F01LogDown + (1 : Rat))) = N3.frac (-28922400953) (1070589226823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G028082F01LogDown = ((q11EdgeS002G028082F01LogDown - (1 : Rat)) / (q11EdgeS002G028082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G028082F01LogDown = N3.frac (-28922400953) (1070589226823) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G028082F01LogY = N3.frac (-28922400953) (1070589226823) := rfl
  have hInt23 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-28922400953 : Int) * 1070589226823 = (-28922400953 : Int) * 1070589226823 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G028082F01LogDown = q11EdgeS002G028082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G028082F01LogH0 : Rat := ((6855475998623693733544410608307446177601773584054928319249656796616998374481567227894738278287639317866401147942189030604972 : Rat) / 6853807891816739447974828032266935527730792069915608948273222068788581103300875863231198675168008661002974542960246198353785)
def q11EdgeS002G028082F01LogH1 : Rat := ((1994137817233909957800997879906761605049071617224714708435001162663872132490228959214965677435959843 : Rat) / 5979793538771711436639811867345759135343575360761480087591485189604356639255829296726308796633710665)
def q11EdgeS002G028082F01LogH2 : Rat := ((1043991393882218277601933184267122894853998011428376896270684209675762990432 : Rat) / 5217235634665206494686000980443322013120520989083528475933906195996454351385)
def q11EdgeS002G028082F01LogH3 : Rat := ((130128754525738644711500836586091256520716609353359 : Rat) / 910384196080841028303473895628214062647801103973013)
def q11EdgeS002G028082F01LogH4 : Rat := ((12615302765976133227180500 : Rat) / 113469967966357425324659571)
def q11EdgeS002G028082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082F01LogP1 : Rat := ((836505276886095308209 : Rat) / 1146161292589468942673329)
def q11EdgeS002G028082F01LogP2 : Rat := ((699741078258282977496514116598002702787681 : Rat) / 1313685708630362234204147035538548430949207942241)
def q11EdgeS002G028082F01LogP3 : Rat := ((585337104417019887782594573994620319314181631785421219183373329 : Rat) / 1505695709860088454454834337790280523267105624555130873285398613563190289)
def q11EdgeS002G028082F01LogP4 : Rat := ((489637576602064502271631154845473025352571784761427918250753567351363537248565357761 : Rat) / 1725770141059656980271229976145962232422388271504034657313559939279756605845838180873393592102081)
def q11EdgeS002G028082F01LogP5 : Rat := ((409584416589346667992447638240290339213074082289853621419426730822575683111160158532576019564313645160049 : Rat) / 1978010935589246593932129302241539834842941434319079061550713439765824272236905011033534971188458488023946477044804097649)
def q11EdgeS002G028082F01LogP6 : Rat := ((342619525807301243024043365902457309814390360540974753054034742373658111940113047115108434919111834717735766224161879788542241 : Rat) / 2267119570691075672205924142919869492618297777284205996348106177499044441430832268724961759513985556282553197230269972219175817988521615623903521)
theorem q11EdgeS002G028082F01LogH6_exact : hsum (q11EdgeS002G028082F01LogY ^ 2) 6 0 = q11EdgeS002G028082F01LogH6 := by
  have hBridge1 : q11EdgeS002G028082F01LogY = N3.frac (-28922400953) (1070589226823) := rfl
  have hInt2 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28922400953 : Int) * (-28922400953 : Int) * (1146161292589468942673329 : Int) = (836505276886095308209 : Int) * 1070589226823 * 1070589226823 := rfl
  have hBridge6 : (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) = N3.frac (836505276886095308209) (1146161292589468942673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F01LogY ^ 2) = (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) := pow_two q11EdgeS002G028082F01LogY
  have hBridge8 : (q11EdgeS002G028082F01LogY ^ 2) = N3.frac (836505276886095308209) (1146161292589468942673329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G028082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G028082F01LogH5_exact : hsum (q11EdgeS002G028082F01LogY ^ 2) 5 1 = q11EdgeS002G028082F01LogH5 := by
  have hBridge1 : q11EdgeS002G028082F01LogY = N3.frac (-28922400953) (1070589226823) := rfl
  have hInt2 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28922400953 : Int) * (-28922400953 : Int) * (1146161292589468942673329 : Int) = (836505276886095308209 : Int) * 1070589226823 * 1070589226823 := rfl
  have hBridge6 : (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) = N3.frac (836505276886095308209) (1146161292589468942673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F01LogY ^ 2) = (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) := pow_two q11EdgeS002G028082F01LogY
  have hBridge8 : (q11EdgeS002G028082F01LogY ^ 2) = N3.frac (836505276886095308209) (1146161292589468942673329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (836505276886095308209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1146161292589468942673329 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G028082F01LogY ^ 2) * q11EdgeS002G028082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082F01LogY ^ 2) * q11EdgeS002G028082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082F01LogY ^ 2) * q11EdgeS002G028082F01LogH6)) = q11EdgeS002G028082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F01LogY ^ 2) 5 0 q11EdgeS002G028082F01LogH6 q11EdgeS002G028082F01LogH5 q11EdgeS002G028082F01LogH6_exact hBridge32
theorem q11EdgeS002G028082F01LogH4_exact : hsum (q11EdgeS002G028082F01LogY ^ 2) 4 2 = q11EdgeS002G028082F01LogH4 := by
  have hBridge1 : q11EdgeS002G028082F01LogY = N3.frac (-28922400953) (1070589226823) := rfl
  have hInt2 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28922400953 : Int) * (-28922400953 : Int) * (1146161292589468942673329 : Int) = (836505276886095308209 : Int) * 1070589226823 * 1070589226823 := rfl
  have hBridge6 : (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) = N3.frac (836505276886095308209) (1146161292589468942673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F01LogY ^ 2) = (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) := pow_two q11EdgeS002G028082F01LogY
  have hBridge8 : (q11EdgeS002G028082F01LogY ^ 2) = N3.frac (836505276886095308209) (1146161292589468942673329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F01LogH4 = N3.frac (12615302765976133227180500) (113469967966357425324659571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12607774218484158369406619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (836505276886095308209 : Int) * (1 : Int) * (12607774218484158369406619 : Int) = (836505276886095308209 : Int) * 1146161292589468942673329 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G028082F01LogY ^ 2) * q11EdgeS002G028082F01LogH5) = N3.frac (836505276886095308209) (12607774218484158369406619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12607774218484158369406619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113469967966357425324659571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12607774218484158369406619 + (836505276886095308209 : Int) * 9) * (113469967966357425324659571 : Int) = (12615302765976133227180500 : Int) * 9 * 12607774218484158369406619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082F01LogY ^ 2) * q11EdgeS002G028082F01LogH5)) = N3.frac (12615302765976133227180500) (113469967966357425324659571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113469967966357425324659571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113469967966357425324659571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12615302765976133227180500 : Int) * 113469967966357425324659571 = (12615302765976133227180500 : Int) * 113469967966357425324659571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082F01LogY ^ 2) * q11EdgeS002G028082F01LogH5)) = q11EdgeS002G028082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F01LogY ^ 2) 4 1 q11EdgeS002G028082F01LogH5 q11EdgeS002G028082F01LogH4 q11EdgeS002G028082F01LogH5_exact hBridge32
theorem q11EdgeS002G028082F01LogH3_exact : hsum (q11EdgeS002G028082F01LogY ^ 2) 3 3 = q11EdgeS002G028082F01LogH3 := by
  have hBridge1 : q11EdgeS002G028082F01LogY = N3.frac (-28922400953) (1070589226823) := rfl
  have hInt2 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28922400953 : Int) * (-28922400953 : Int) * (1146161292589468942673329 : Int) = (836505276886095308209 : Int) * 1070589226823 * 1070589226823 := rfl
  have hBridge6 : (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) = N3.frac (836505276886095308209) (1146161292589468942673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F01LogY ^ 2) = (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) := pow_two q11EdgeS002G028082F01LogY
  have hBridge8 : (q11EdgeS002G028082F01LogY ^ 2) = N3.frac (836505276886095308209) (1146161292589468942673329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F01LogH3 = N3.frac (130128754525738644711500836586091256520716609353359) (910384196080841028303473895628214062647801103973013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F01LogH4 = N3.frac (12615302765976133227180500) (113469967966357425324659571) := rfl
  have hInt19 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113469967966357425324659571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130054885154405861186210556518316294663971586281859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (836505276886095308209 : Int) * (12615302765976133227180500 : Int) * (130054885154405861186210556518316294663971586281859 : Int) = (10552767333254789327182866824994550963574724500 : Int) * 1146161292589468942673329 * 113469967966357425324659571 := rfl
  have hBridge23 : ((q11EdgeS002G028082F01LogY ^ 2) * q11EdgeS002G028082F01LogH4) = N3.frac (10552767333254789327182866824994550963574724500) (130054885154405861186210556518316294663971586281859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130054885154405861186210556518316294663971586281859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (910384196080841028303473895628214062647801103973013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 130054885154405861186210556518316294663971586281859 + (10552767333254789327182866824994550963574724500 : Int) * 7) * (910384196080841028303473895628214062647801103973013 : Int) = (130128754525738644711500836586091256520716609353359 : Int) * 7 * 130054885154405861186210556518316294663971586281859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082F01LogY ^ 2) * q11EdgeS002G028082F01LogH4)) = N3.frac (130128754525738644711500836586091256520716609353359) (910384196080841028303473895628214062647801103973013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (910384196080841028303473895628214062647801103973013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (910384196080841028303473895628214062647801103973013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130128754525738644711500836586091256520716609353359 : Int) * 910384196080841028303473895628214062647801103973013 = (130128754525738644711500836586091256520716609353359 : Int) * 910384196080841028303473895628214062647801103973013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082F01LogY ^ 2) * q11EdgeS002G028082F01LogH4)) = q11EdgeS002G028082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F01LogY ^ 2) 3 2 q11EdgeS002G028082F01LogH4 q11EdgeS002G028082F01LogH3 q11EdgeS002G028082F01LogH4_exact hBridge32
theorem q11EdgeS002G028082F01LogH2_exact : hsum (q11EdgeS002G028082F01LogY ^ 2) 2 4 = q11EdgeS002G028082F01LogH2 := by
  have hBridge1 : q11EdgeS002G028082F01LogY = N3.frac (-28922400953) (1070589226823) := rfl
  have hInt2 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28922400953 : Int) * (-28922400953 : Int) * (1146161292589468942673329 : Int) = (836505276886095308209 : Int) * 1070589226823 * 1070589226823 := rfl
  have hBridge6 : (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) = N3.frac (836505276886095308209) (1146161292589468942673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F01LogY ^ 2) = (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) := pow_two q11EdgeS002G028082F01LogY
  have hBridge8 : (q11EdgeS002G028082F01LogY ^ 2) = N3.frac (836505276886095308209) (1146161292589468942673329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F01LogH2 = N3.frac (1043991393882218277601933184267122894853998011428376896270684209675762990432) (5217235634665206494686000980443322013120520989083528475933906195996454351385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F01LogH3 = N3.frac (130128754525738644711500836586091256520716609353359) (910384196080841028303473895628214062647801103973013) := rfl
  have hInt19 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (910384196080841028303473895628214062647801103973013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1043447126933041298937200196088664402624104197816705695186781239199290870277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (836505276886095308209 : Int) * (130128754525738644711500836586091256520716609353359 : Int) * (1043447126933041298937200196088664402624104197816705695186781239199290870277 : Int) = (108853389835395732946597635691698445978762722334240216780594095294424031 : Int) * 1146161292589468942673329 * 910384196080841028303473895628214062647801103973013 := rfl
  have hBridge23 : ((q11EdgeS002G028082F01LogY ^ 2) * q11EdgeS002G028082F01LogH3) = N3.frac (108853389835395732946597635691698445978762722334240216780594095294424031) (1043447126933041298937200196088664402624104197816705695186781239199290870277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1043447126933041298937200196088664402624104197816705695186781239199290870277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5217235634665206494686000980443322013120520989083528475933906195996454351385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1043447126933041298937200196088664402624104197816705695186781239199290870277 + (108853389835395732946597635691698445978762722334240216780594095294424031 : Int) * 5) * (5217235634665206494686000980443322013120520989083528475933906195996454351385 : Int) = (1043991393882218277601933184267122894853998011428376896270684209675762990432 : Int) * 5 * 1043447126933041298937200196088664402624104197816705695186781239199290870277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082F01LogY ^ 2) * q11EdgeS002G028082F01LogH3)) = N3.frac (1043991393882218277601933184267122894853998011428376896270684209675762990432) (5217235634665206494686000980443322013120520989083528475933906195996454351385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5217235634665206494686000980443322013120520989083528475933906195996454351385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5217235634665206494686000980443322013120520989083528475933906195996454351385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1043991393882218277601933184267122894853998011428376896270684209675762990432 : Int) * 5217235634665206494686000980443322013120520989083528475933906195996454351385 = (1043991393882218277601933184267122894853998011428376896270684209675762990432 : Int) * 5217235634665206494686000980443322013120520989083528475933906195996454351385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082F01LogY ^ 2) * q11EdgeS002G028082F01LogH3)) = q11EdgeS002G028082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F01LogY ^ 2) 2 3 q11EdgeS002G028082F01LogH3 q11EdgeS002G028082F01LogH2 q11EdgeS002G028082F01LogH3_exact hBridge32
theorem q11EdgeS002G028082F01LogH1_exact : hsum (q11EdgeS002G028082F01LogY ^ 2) 1 5 = q11EdgeS002G028082F01LogH1 := by
  have hBridge1 : q11EdgeS002G028082F01LogY = N3.frac (-28922400953) (1070589226823) := rfl
  have hInt2 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28922400953 : Int) * (-28922400953 : Int) * (1146161292589468942673329 : Int) = (836505276886095308209 : Int) * 1070589226823 * 1070589226823 := rfl
  have hBridge6 : (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) = N3.frac (836505276886095308209) (1146161292589468942673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F01LogY ^ 2) = (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) := pow_two q11EdgeS002G028082F01LogY
  have hBridge8 : (q11EdgeS002G028082F01LogY ^ 2) = N3.frac (836505276886095308209) (1146161292589468942673329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F01LogH1 = N3.frac (1994137817233909957800997879906761605049071617224714708435001162663872132490228959214965677435959843) (5979793538771711436639811867345759135343575360761480087591485189604356639255829296726308796633710665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F01LogH2 = N3.frac (1043991393882218277601933184267122894853998011428376896270684209675762990432) (5217235634665206494686000980443322013120520989083528475933906195996454351385) := rfl
  have hInt19 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5217235634665206494686000980443322013120520989083528475933906195996454351385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5979793538771711436639811867345759135343575360761480087591485189604356639255829296726308796633710665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (836505276886095308209 : Int) * (1043991393882218277601933184267122894853998011428376896270684209675762990432 : Int) * (5979793538771711436639811867345759135343575360761480087591485189604356639255829296726308796633710665 : Int) = (873304310006145587727257458175226601213163637554679237839432795753252738285860306196078558056288 : Int) * 1146161292589468942673329 * 5217235634665206494686000980443322013120520989083528475933906195996454351385 := rfl
  have hBridge23 : ((q11EdgeS002G028082F01LogY ^ 2) * q11EdgeS002G028082F01LogH2) = N3.frac (873304310006145587727257458175226601213163637554679237839432795753252738285860306196078558056288) (5979793538771711436639811867345759135343575360761480087591485189604356639255829296726308796633710665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5979793538771711436639811867345759135343575360761480087591485189604356639255829296726308796633710665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5979793538771711436639811867345759135343575360761480087591485189604356639255829296726308796633710665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5979793538771711436639811867345759135343575360761480087591485189604356639255829296726308796633710665 + (873304310006145587727257458175226601213163637554679237839432795753252738285860306196078558056288 : Int) * 3) * (5979793538771711436639811867345759135343575360761480087591485189604356639255829296726308796633710665 : Int) = (1994137817233909957800997879906761605049071617224714708435001162663872132490228959214965677435959843 : Int) * 3 * 5979793538771711436639811867345759135343575360761480087591485189604356639255829296726308796633710665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082F01LogY ^ 2) * q11EdgeS002G028082F01LogH2)) = N3.frac (1994137817233909957800997879906761605049071617224714708435001162663872132490228959214965677435959843) (5979793538771711436639811867345759135343575360761480087591485189604356639255829296726308796633710665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5979793538771711436639811867345759135343575360761480087591485189604356639255829296726308796633710665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5979793538771711436639811867345759135343575360761480087591485189604356639255829296726308796633710665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1994137817233909957800997879906761605049071617224714708435001162663872132490228959214965677435959843 : Int) * 5979793538771711436639811867345759135343575360761480087591485189604356639255829296726308796633710665 = (1994137817233909957800997879906761605049071617224714708435001162663872132490228959214965677435959843 : Int) * 5979793538771711436639811867345759135343575360761480087591485189604356639255829296726308796633710665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082F01LogY ^ 2) * q11EdgeS002G028082F01LogH2)) = q11EdgeS002G028082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F01LogY ^ 2) 1 4 q11EdgeS002G028082F01LogH2 q11EdgeS002G028082F01LogH1 q11EdgeS002G028082F01LogH2_exact hBridge32
theorem q11EdgeS002G028082F01LogH0_exact : hsum (q11EdgeS002G028082F01LogY ^ 2) 0 6 = q11EdgeS002G028082F01LogH0 := by
  have hBridge1 : q11EdgeS002G028082F01LogY = N3.frac (-28922400953) (1070589226823) := rfl
  have hInt2 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28922400953 : Int) * (-28922400953 : Int) * (1146161292589468942673329 : Int) = (836505276886095308209 : Int) * 1070589226823 * 1070589226823 := rfl
  have hBridge6 : (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) = N3.frac (836505276886095308209) (1146161292589468942673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F01LogY ^ 2) = (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) := pow_two q11EdgeS002G028082F01LogY
  have hBridge8 : (q11EdgeS002G028082F01LogY ^ 2) = N3.frac (836505276886095308209) (1146161292589468942673329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F01LogH0 = N3.frac (6855475998623693733544410608307446177601773584054928319249656796616998374481567227894738278287639317866401147942189030604972) (6853807891816739447974828032266935527730792069915608948273222068788581103300875863231198675168008661002974542960246198353785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F01LogH1 = N3.frac (1994137817233909957800997879906761605049071617224714708435001162663872132490228959214965677435959843) (5979793538771711436639811867345759135343575360761480087591485189604356639255829296726308796633710665) := rfl
  have hInt19 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5979793538771711436639811867345759135343575360761480087591485189604356639255829296726308796633710665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6853807891816739447974828032266935527730792069915608948273222068788581103300875863231198675168008661002974542960246198353785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (836505276886095308209 : Int) * (1994137817233909957800997879906761605049071617224714708435001162663872132490228959214965677435959843 : Int) * (6853807891816739447974828032266935527730792069915608948273222068788581103300875863231198675168008661002974542960246198353785 : Int) = (1668106806954285569582576040510649870981514139319370976434727828417271180691364663539603119630656863426604981942832251187 : Int) * 1146161292589468942673329 * 5979793538771711436639811867345759135343575360761480087591485189604356639255829296726308796633710665 := rfl
  have hBridge23 : ((q11EdgeS002G028082F01LogY ^ 2) * q11EdgeS002G028082F01LogH1) = N3.frac (1668106806954285569582576040510649870981514139319370976434727828417271180691364663539603119630656863426604981942832251187) (6853807891816739447974828032266935527730792069915608948273222068788581103300875863231198675168008661002974542960246198353785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6853807891816739447974828032266935527730792069915608948273222068788581103300875863231198675168008661002974542960246198353785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6853807891816739447974828032266935527730792069915608948273222068788581103300875863231198675168008661002974542960246198353785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6853807891816739447974828032266935527730792069915608948273222068788581103300875863231198675168008661002974542960246198353785 + (1668106806954285569582576040510649870981514139319370976434727828417271180691364663539603119630656863426604981942832251187 : Int) * 1) * (6853807891816739447974828032266935527730792069915608948273222068788581103300875863231198675168008661002974542960246198353785 : Int) = (6855475998623693733544410608307446177601773584054928319249656796616998374481567227894738278287639317866401147942189030604972 : Int) * 1 * 6853807891816739447974828032266935527730792069915608948273222068788581103300875863231198675168008661002974542960246198353785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082F01LogY ^ 2) * q11EdgeS002G028082F01LogH1)) = N3.frac (6855475998623693733544410608307446177601773584054928319249656796616998374481567227894738278287639317866401147942189030604972) (6853807891816739447974828032266935527730792069915608948273222068788581103300875863231198675168008661002974542960246198353785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6853807891816739447974828032266935527730792069915608948273222068788581103300875863231198675168008661002974542960246198353785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6853807891816739447974828032266935527730792069915608948273222068788581103300875863231198675168008661002974542960246198353785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6855475998623693733544410608307446177601773584054928319249656796616998374481567227894738278287639317866401147942189030604972 : Int) * 6853807891816739447974828032266935527730792069915608948273222068788581103300875863231198675168008661002974542960246198353785 = (6855475998623693733544410608307446177601773584054928319249656796616998374481567227894738278287639317866401147942189030604972 : Int) * 6853807891816739447974828032266935527730792069915608948273222068788581103300875863231198675168008661002974542960246198353785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082F01LogY ^ 2) * q11EdgeS002G028082F01LogH1)) = q11EdgeS002G028082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F01LogY ^ 2) 0 5 q11EdgeS002G028082F01LogH1 q11EdgeS002G028082F01LogH0 q11EdgeS002G028082F01LogH1_exact hBridge32
theorem q11EdgeS002G028082F01LogP0_exact : (q11EdgeS002G028082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G028082F01LogP0 := by
  have hBridge1 : q11EdgeS002G028082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G028082F01LogP1_exact : (q11EdgeS002G028082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G028082F01LogP1 := by
  have hBridge1 : q11EdgeS002G028082F01LogP1 = N3.frac (836505276886095308209) (1146161292589468942673329) := rfl
  have hBridge2 : q11EdgeS002G028082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082F01LogY = N3.frac (-28922400953) (1070589226823) := rfl
  have hInt4 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28922400953 : Int) * (-28922400953 : Int) * (1146161292589468942673329 : Int) = (836505276886095308209 : Int) * 1070589226823 * 1070589226823 := rfl
  have hBridge8 : (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) = N3.frac (836505276886095308209) (1146161292589468942673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F01LogY ^ 2) = (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) := pow_two q11EdgeS002G028082F01LogY
  have hBridge10 : (q11EdgeS002G028082F01LogY ^ 2) = N3.frac (836505276886095308209) (1146161292589468942673329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (836505276886095308209 : Int) * (1146161292589468942673329 : Int) = (836505276886095308209 : Int) * 1 * 1146161292589468942673329 := rfl
  have hBridge15 : (q11EdgeS002G028082F01LogP0 * (q11EdgeS002G028082F01LogY ^ 2)) = N3.frac (836505276886095308209) (1146161292589468942673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (836505276886095308209 : Int) * 1146161292589468942673329 = (836505276886095308209 : Int) * 1146161292589468942673329 := rfl
  have hBridge19 : (q11EdgeS002G028082F01LogP0 * (q11EdgeS002G028082F01LogY ^ 2)) = q11EdgeS002G028082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F01LogY ^ 2) 0 q11EdgeS002G028082F01LogP0 q11EdgeS002G028082F01LogP1 q11EdgeS002G028082F01LogP0_exact hBridge19
theorem q11EdgeS002G028082F01LogP2_exact : (q11EdgeS002G028082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G028082F01LogP2 := by
  have hBridge1 : q11EdgeS002G028082F01LogP2 = N3.frac (699741078258282977496514116598002702787681) (1313685708630362234204147035538548430949207942241) := rfl
  have hBridge2 : q11EdgeS002G028082F01LogP1 = N3.frac (836505276886095308209) (1146161292589468942673329) := rfl
  have hBridge3 : q11EdgeS002G028082F01LogY = N3.frac (-28922400953) (1070589226823) := rfl
  have hInt4 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28922400953 : Int) * (-28922400953 : Int) * (1146161292589468942673329 : Int) = (836505276886095308209 : Int) * 1070589226823 * 1070589226823 := rfl
  have hBridge8 : (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) = N3.frac (836505276886095308209) (1146161292589468942673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F01LogY ^ 2) = (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) := pow_two q11EdgeS002G028082F01LogY
  have hBridge10 : (q11EdgeS002G028082F01LogY ^ 2) = N3.frac (836505276886095308209) (1146161292589468942673329) := hBridge9.trans hBridge8
  have hInt11 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1313685708630362234204147035538548430949207942241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (836505276886095308209 : Int) * (836505276886095308209 : Int) * (1313685708630362234204147035538548430949207942241 : Int) = (699741078258282977496514116598002702787681 : Int) * 1146161292589468942673329 * 1146161292589468942673329 := rfl
  have hBridge15 : (q11EdgeS002G028082F01LogP1 * (q11EdgeS002G028082F01LogY ^ 2)) = N3.frac (699741078258282977496514116598002702787681) (1313685708630362234204147035538548430949207942241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1313685708630362234204147035538548430949207942241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1313685708630362234204147035538548430949207942241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (699741078258282977496514116598002702787681 : Int) * 1313685708630362234204147035538548430949207942241 = (699741078258282977496514116598002702787681 : Int) * 1313685708630362234204147035538548430949207942241 := rfl
  have hBridge19 : (q11EdgeS002G028082F01LogP1 * (q11EdgeS002G028082F01LogY ^ 2)) = q11EdgeS002G028082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F01LogY ^ 2) 1 q11EdgeS002G028082F01LogP1 q11EdgeS002G028082F01LogP2 q11EdgeS002G028082F01LogP1_exact hBridge19
theorem q11EdgeS002G028082F01LogP3_exact : (q11EdgeS002G028082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G028082F01LogP3 := by
  have hBridge1 : q11EdgeS002G028082F01LogP3 = N3.frac (585337104417019887782594573994620319314181631785421219183373329) (1505695709860088454454834337790280523267105624555130873285398613563190289) := rfl
  have hBridge2 : q11EdgeS002G028082F01LogP2 = N3.frac (699741078258282977496514116598002702787681) (1313685708630362234204147035538548430949207942241) := rfl
  have hBridge3 : q11EdgeS002G028082F01LogY = N3.frac (-28922400953) (1070589226823) := rfl
  have hInt4 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28922400953 : Int) * (-28922400953 : Int) * (1146161292589468942673329 : Int) = (836505276886095308209 : Int) * 1070589226823 * 1070589226823 := rfl
  have hBridge8 : (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) = N3.frac (836505276886095308209) (1146161292589468942673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F01LogY ^ 2) = (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) := pow_two q11EdgeS002G028082F01LogY
  have hBridge10 : (q11EdgeS002G028082F01LogY ^ 2) = N3.frac (836505276886095308209) (1146161292589468942673329) := hBridge9.trans hBridge8
  have hInt11 : (1313685708630362234204147035538548430949207942241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1505695709860088454454834337790280523267105624555130873285398613563190289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (699741078258282977496514116598002702787681 : Int) * (836505276886095308209 : Int) * (1505695709860088454454834337790280523267105624555130873285398613563190289 : Int) = (585337104417019887782594573994620319314181631785421219183373329 : Int) * 1313685708630362234204147035538548430949207942241 * 1146161292589468942673329 := rfl
  have hBridge15 : (q11EdgeS002G028082F01LogP2 * (q11EdgeS002G028082F01LogY ^ 2)) = N3.frac (585337104417019887782594573994620319314181631785421219183373329) (1505695709860088454454834337790280523267105624555130873285398613563190289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1505695709860088454454834337790280523267105624555130873285398613563190289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1505695709860088454454834337790280523267105624555130873285398613563190289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (585337104417019887782594573994620319314181631785421219183373329 : Int) * 1505695709860088454454834337790280523267105624555130873285398613563190289 = (585337104417019887782594573994620319314181631785421219183373329 : Int) * 1505695709860088454454834337790280523267105624555130873285398613563190289 := rfl
  have hBridge19 : (q11EdgeS002G028082F01LogP2 * (q11EdgeS002G028082F01LogY ^ 2)) = q11EdgeS002G028082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F01LogY ^ 2) 2 q11EdgeS002G028082F01LogP2 q11EdgeS002G028082F01LogP3 q11EdgeS002G028082F01LogP2_exact hBridge19
theorem q11EdgeS002G028082F01LogP4_exact : (q11EdgeS002G028082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G028082F01LogP4 := by
  have hBridge1 : q11EdgeS002G028082F01LogP4 = N3.frac (489637576602064502271631154845473025352571784761427918250753567351363537248565357761) (1725770141059656980271229976145962232422388271504034657313559939279756605845838180873393592102081) := rfl
  have hBridge2 : q11EdgeS002G028082F01LogP3 = N3.frac (585337104417019887782594573994620319314181631785421219183373329) (1505695709860088454454834337790280523267105624555130873285398613563190289) := rfl
  have hBridge3 : q11EdgeS002G028082F01LogY = N3.frac (-28922400953) (1070589226823) := rfl
  have hInt4 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28922400953 : Int) * (-28922400953 : Int) * (1146161292589468942673329 : Int) = (836505276886095308209 : Int) * 1070589226823 * 1070589226823 := rfl
  have hBridge8 : (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) = N3.frac (836505276886095308209) (1146161292589468942673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F01LogY ^ 2) = (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) := pow_two q11EdgeS002G028082F01LogY
  have hBridge10 : (q11EdgeS002G028082F01LogY ^ 2) = N3.frac (836505276886095308209) (1146161292589468942673329) := hBridge9.trans hBridge8
  have hInt11 : (1505695709860088454454834337790280523267105624555130873285398613563190289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1725770141059656980271229976145962232422388271504034657313559939279756605845838180873393592102081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (585337104417019887782594573994620319314181631785421219183373329 : Int) * (836505276886095308209 : Int) * (1725770141059656980271229976145962232422388271504034657313559939279756605845838180873393592102081 : Int) = (489637576602064502271631154845473025352571784761427918250753567351363537248565357761 : Int) * 1505695709860088454454834337790280523267105624555130873285398613563190289 * 1146161292589468942673329 := rfl
  have hBridge15 : (q11EdgeS002G028082F01LogP3 * (q11EdgeS002G028082F01LogY ^ 2)) = N3.frac (489637576602064502271631154845473025352571784761427918250753567351363537248565357761) (1725770141059656980271229976145962232422388271504034657313559939279756605845838180873393592102081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1725770141059656980271229976145962232422388271504034657313559939279756605845838180873393592102081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1725770141059656980271229976145962232422388271504034657313559939279756605845838180873393592102081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (489637576602064502271631154845473025352571784761427918250753567351363537248565357761 : Int) * 1725770141059656980271229976145962232422388271504034657313559939279756605845838180873393592102081 = (489637576602064502271631154845473025352571784761427918250753567351363537248565357761 : Int) * 1725770141059656980271229976145962232422388271504034657313559939279756605845838180873393592102081 := rfl
  have hBridge19 : (q11EdgeS002G028082F01LogP3 * (q11EdgeS002G028082F01LogY ^ 2)) = q11EdgeS002G028082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F01LogY ^ 2) 3 q11EdgeS002G028082F01LogP3 q11EdgeS002G028082F01LogP4 q11EdgeS002G028082F01LogP3_exact hBridge19
theorem q11EdgeS002G028082F01LogP5_exact : (q11EdgeS002G028082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G028082F01LogP5 := by
  have hBridge1 : q11EdgeS002G028082F01LogP5 = N3.frac (409584416589346667992447638240290339213074082289853621419426730822575683111160158532576019564313645160049) (1978010935589246593932129302241539834842941434319079061550713439765824272236905011033534971188458488023946477044804097649) := rfl
  have hBridge2 : q11EdgeS002G028082F01LogP4 = N3.frac (489637576602064502271631154845473025352571784761427918250753567351363537248565357761) (1725770141059656980271229976145962232422388271504034657313559939279756605845838180873393592102081) := rfl
  have hBridge3 : q11EdgeS002G028082F01LogY = N3.frac (-28922400953) (1070589226823) := rfl
  have hInt4 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28922400953 : Int) * (-28922400953 : Int) * (1146161292589468942673329 : Int) = (836505276886095308209 : Int) * 1070589226823 * 1070589226823 := rfl
  have hBridge8 : (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) = N3.frac (836505276886095308209) (1146161292589468942673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F01LogY ^ 2) = (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) := pow_two q11EdgeS002G028082F01LogY
  have hBridge10 : (q11EdgeS002G028082F01LogY ^ 2) = N3.frac (836505276886095308209) (1146161292589468942673329) := hBridge9.trans hBridge8
  have hInt11 : (1725770141059656980271229976145962232422388271504034657313559939279756605845838180873393592102081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1978010935589246593932129302241539834842941434319079061550713439765824272236905011033534971188458488023946477044804097649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (489637576602064502271631154845473025352571784761427918250753567351363537248565357761 : Int) * (836505276886095308209 : Int) * (1978010935589246593932129302241539834842941434319079061550713439765824272236905011033534971188458488023946477044804097649 : Int) = (409584416589346667992447638240290339213074082289853621419426730822575683111160158532576019564313645160049 : Int) * 1725770141059656980271229976145962232422388271504034657313559939279756605845838180873393592102081 * 1146161292589468942673329 := rfl
  have hBridge15 : (q11EdgeS002G028082F01LogP4 * (q11EdgeS002G028082F01LogY ^ 2)) = N3.frac (409584416589346667992447638240290339213074082289853621419426730822575683111160158532576019564313645160049) (1978010935589246593932129302241539834842941434319079061550713439765824272236905011033534971188458488023946477044804097649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1978010935589246593932129302241539834842941434319079061550713439765824272236905011033534971188458488023946477044804097649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1978010935589246593932129302241539834842941434319079061550713439765824272236905011033534971188458488023946477044804097649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (409584416589346667992447638240290339213074082289853621419426730822575683111160158532576019564313645160049 : Int) * 1978010935589246593932129302241539834842941434319079061550713439765824272236905011033534971188458488023946477044804097649 = (409584416589346667992447638240290339213074082289853621419426730822575683111160158532576019564313645160049 : Int) * 1978010935589246593932129302241539834842941434319079061550713439765824272236905011033534971188458488023946477044804097649 := rfl
  have hBridge19 : (q11EdgeS002G028082F01LogP4 * (q11EdgeS002G028082F01LogY ^ 2)) = q11EdgeS002G028082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F01LogY ^ 2) 4 q11EdgeS002G028082F01LogP4 q11EdgeS002G028082F01LogP5 q11EdgeS002G028082F01LogP4_exact hBridge19
theorem q11EdgeS002G028082F01LogP6_exact : (q11EdgeS002G028082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G028082F01LogP6 := by
  have hBridge1 : q11EdgeS002G028082F01LogP6 = N3.frac (342619525807301243024043365902457309814390360540974753054034742373658111940113047115108434919111834717735766224161879788542241) (2267119570691075672205924142919869492618297777284205996348106177499044441430832268724961759513985556282553197230269972219175817988521615623903521) := rfl
  have hBridge2 : q11EdgeS002G028082F01LogP5 = N3.frac (409584416589346667992447638240290339213074082289853621419426730822575683111160158532576019564313645160049) (1978010935589246593932129302241539834842941434319079061550713439765824272236905011033534971188458488023946477044804097649) := rfl
  have hBridge3 : q11EdgeS002G028082F01LogY = N3.frac (-28922400953) (1070589226823) := rfl
  have hInt4 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28922400953 : Int) * (-28922400953 : Int) * (1146161292589468942673329 : Int) = (836505276886095308209 : Int) * 1070589226823 * 1070589226823 := rfl
  have hBridge8 : (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) = N3.frac (836505276886095308209) (1146161292589468942673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F01LogY ^ 2) = (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) := pow_two q11EdgeS002G028082F01LogY
  have hBridge10 : (q11EdgeS002G028082F01LogY ^ 2) = N3.frac (836505276886095308209) (1146161292589468942673329) := hBridge9.trans hBridge8
  have hInt11 : (1978010935589246593932129302241539834842941434319079061550713439765824272236905011033534971188458488023946477044804097649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2267119570691075672205924142919869492618297777284205996348106177499044441430832268724961759513985556282553197230269972219175817988521615623903521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (409584416589346667992447638240290339213074082289853621419426730822575683111160158532576019564313645160049 : Int) * (836505276886095308209 : Int) * (2267119570691075672205924142919869492618297777284205996348106177499044441430832268724961759513985556282553197230269972219175817988521615623903521 : Int) = (342619525807301243024043365902457309814390360540974753054034742373658111940113047115108434919111834717735766224161879788542241 : Int) * 1978010935589246593932129302241539834842941434319079061550713439765824272236905011033534971188458488023946477044804097649 * 1146161292589468942673329 := rfl
  have hBridge15 : (q11EdgeS002G028082F01LogP5 * (q11EdgeS002G028082F01LogY ^ 2)) = N3.frac (342619525807301243024043365902457309814390360540974753054034742373658111940113047115108434919111834717735766224161879788542241) (2267119570691075672205924142919869492618297777284205996348106177499044441430832268724961759513985556282553197230269972219175817988521615623903521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2267119570691075672205924142919869492618297777284205996348106177499044441430832268724961759513985556282553197230269972219175817988521615623903521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2267119570691075672205924142919869492618297777284205996348106177499044441430832268724961759513985556282553197230269972219175817988521615623903521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (342619525807301243024043365902457309814390360540974753054034742373658111940113047115108434919111834717735766224161879788542241 : Int) * 2267119570691075672205924142919869492618297777284205996348106177499044441430832268724961759513985556282553197230269972219175817988521615623903521 = (342619525807301243024043365902457309814390360540974753054034742373658111940113047115108434919111834717735766224161879788542241 : Int) * 2267119570691075672205924142919869492618297777284205996348106177499044441430832268724961759513985556282553197230269972219175817988521615623903521 := rfl
  have hBridge19 : (q11EdgeS002G028082F01LogP5 * (q11EdgeS002G028082F01LogY ^ 2)) = q11EdgeS002G028082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F01LogY ^ 2) 5 q11EdgeS002G028082F01LogP5 q11EdgeS002G028082F01LogP6 q11EdgeS002G028082F01LogP5_exact hBridge19
def q11EdgeS002G028082F01LogPositive : QI := ⟨((1494535788843 : Rat) / 549755813888), ((373633947211 : Rat) / 137438953472)⟩
theorem q11EdgeS002G028082F01LogPositive_exact : logPos q11EdgeS002G028082F01LogArgument q11EdgeS002G028082F01LogK = q11EdgeS002G028082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G028082F01LogArgument q11EdgeS002G028082F01LogK q11EdgeS002G028082F01LogDown q11EdgeS002G028082F01LogUp q11EdgeS002G028082F01LogY q11EdgeS002G028082F01LogH0 q11EdgeS002G028082F01LogP6 q11EdgeS002G028082F01LogPositive
    q11EdgeS002G028082F01LogDown_exact q11EdgeS002G028082F01LogUp_exact q11EdgeS002G028082F01LogY_exact q11EdgeS002G028082F01LogH0_exact q11EdgeS002G028082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F01LogDown = N3.frac (520833412935) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G028082F01LogUp = N3.frac (1041666825871) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G028082F01LogY = N3.frac (-28922400953) (1070589226823) := rfl
  have hBridge7 : q11EdgeS002G028082F01LogH0 = N3.frac (6855475998623693733544410608307446177601773584054928319249656796616998374481567227894738278287639317866401147942189030604972) (6853807891816739447974828032266935527730792069915608948273222068788581103300875863231198675168008661002974542960246198353785) := rfl
  have hBridge8 : q11EdgeS002G028082F01LogP6 = N3.frac (342619525807301243024043365902457309814390360540974753054034742373658111940113047115108434919111834717735766224161879788542241) (2267119570691075672205924142919869492618297777284205996348106177499044441430832268724961759513985556282553197230269972219175817988521615623903521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (520833412935 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 520833412934 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G028082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1070589226823 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070589226822 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-28922400953 : Int) * 1 < (0 : Int) * 1070589226823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28922400952 rfl
  have hBridge16 : q11EdgeS002G028082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G028082F01LogY) = N3.frac (28922400953) (1070589226823) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-28922400953) (1070589226823))
  have hInt18 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6853807891816739447974828032266935527730792069915608948273222068788581103300875863231198675168008661002974542960246198353785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7337612891693458714416214976231045002580898157820331542791049015579347563634112983555391684139620322007742027650961775121303778565575055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-28922400953 : Int) * (6855475998623693733544410608307446177601773584054928319249656796616998374481567227894738278287639317866401147942189030604972 : Int) * (7337612891693458714416214976231045002580898157820331542791049015579347563634112983555391684139620322007742027650961775121303778565575055 : Int) = (-198276825555862546327444989445534591044065743561960484425012961979398400962105130872996346563631998615179470487923462007675388339338316 : Int) * 1070589226823 * 6853807891816739447974828032266935527730792069915608948273222068788581103300875863231198675168008661002974542960246198353785 := rfl
  have hBridge22 : (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogH0) = N3.frac (-198276825555862546327444989445534591044065743561960484425012961979398400962105130872996346563631998615179470487923462007675388339338316) (7337612891693458714416214976231045002580898157820331542791049015579347563634112983555391684139620322007742027650961775121303778565575055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7337612891693458714416214976231045002580898157820331542791049015579347563634112983555391684139620322007742027650961775121303778565575055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7337612891693458714416214976231045002580898157820331542791049015579347563634112983555391684139620322007742027650961775121303778565575055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-198276825555862546327444989445534591044065743561960484425012961979398400962105130872996346563631998615179470487923462007675388339338316 : Int) * (7337612891693458714416214976231045002580898157820331542791049015579347563634112983555391684139620322007742027650961775121303778565575055 : Int) = (-396553651111725092654889978891069182088131487123920968850025923958796801924210261745992693127263997230358940975846924015350776678676632 : Int) * 1 * 7337612891693458714416214976231045002580898157820331542791049015579347563634112983555391684139620322007742027650961775121303778565575055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogH0)) = N3.frac (-396553651111725092654889978891069182088131487123920968850025923958796801924210261745992693127263997230358940975846924015350776678676632) (7337612891693458714416214976231045002580898157820331542791049015579347563634112983555391684139620322007742027650961775121303778565575055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2267119570691075672205924142919869492618297777284205996348106177499044441430832268724961759513985556282553197230269972219175817988521615623903521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2427153788301450395693125319008772029746288723245077550359779354129011988372750626407655774158319460955728177547121354649681128474629931559617667304537343783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28922400953 : Int) * (342619525807301243024043365902457309814390360540974753054034742373658111940113047115108434919111834717735766224161879788542241 : Int) * (2427153788301450395693125319008772029746288723245077550359779354129011988372750626407655774158319460955728177547121354649681128474629931559617667304537343783 : Int) = (9909379299725497565596676447890559002417540016824301793278954093322998858872906272809746098802858606353819411043884763622405549579155673 : Int) * 1070589226823 * 2267119570691075672205924142919869492618297777284205996348106177499044441430832268724961759513985556282553197230269972219175817988521615623903521 := rfl
  have hBridge32 : ((-q11EdgeS002G028082F01LogY) * q11EdgeS002G028082F01LogP6) = N3.frac (9909379299725497565596676447890559002417540016824301793278954093322998858872906272809746098802858606353819411043884763622405549579155673) (2427153788301450395693125319008772029746288723245077550359779354129011988372750626407655774158319460955728177547121354649681128474629931559617667304537343783) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1070589226823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-28922400953 : Int) * (-28922400953 : Int) * (1146161292589468942673329 : Int) = (836505276886095308209 : Int) * 1070589226823 * 1070589226823 := rfl
  have hBridge37 : (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) = N3.frac (836505276886095308209) (1146161292589468942673329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G028082F01LogY ^ 2) = (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogY) := pow_two q11EdgeS002G028082F01LogY
  have hBridge39 : (q11EdgeS002G028082F01LogY ^ 2) = N3.frac (836505276886095308209) (1146161292589468942673329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1146161292589468942673329 - (836505276886095308209 : Int) * 1) * (1146161292589468942673329 : Int) = (1145324787312582847365120 : Int) * 1 * 1146161292589468942673329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G028082F01LogY ^ 2)) = N3.frac (1145324787312582847365120) (1146161292589468942673329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2427153788301450395693125319008772029746288723245077550359779354129011988372750626407655774158319460955728177547121354649681128474629931559617667304537343783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1146161292589468942673329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2425382373610642597959768670199805987420019457918499928960291971944549440181361336576077797544668909364681220096848726248804119030136359073178570711095050240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1145324787312582847365120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9909379299725497565596676447890559002417540016824301793278954093322998858872906272809746098802858606353819411043884763622405549579155673 : Int) * 1146161292589468942673329 * (2425382373610642597959768670199805987420019457918499928960291971944549440181361336576077797544668909364681220096848726248804119030136359073178570711095050240 : Int) = (9909379299725497565596676447890559002417540016824301793278954093322998858872906272809746098802858606353819411043884763622405549579155673 : Int) * 2427153788301450395693125319008772029746288723245077550359779354129011988372750626407655774158319460955728177547121354649681128474629931559617667304537343783 * (1145324787312582847365120 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G028082F01LogY) * q11EdgeS002G028082F01LogP6) / ((1 : Rat) - (q11EdgeS002G028082F01LogY ^ 2))) = N3.frac (9909379299725497565596676447890559002417540016824301793278954093322998858872906272809746098802858606353819411043884763622405549579155673) (2425382373610642597959768670199805987420019457918499928960291971944549440181361336576077797544668909364681220096848726248804119030136359073178570711095050240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2425382373610642597959768670199805987420019457918499928960291971944549440181361336576077797544668909364681220096848726248804119030136359073178570711095050240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1212691186805321298979884335099902993710009728959249964480145985972274720090680668288038898772334454682340610048424363124402059515068179536589285355547525120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9909379299725497565596676447890559002417540016824301793278954093322998858872906272809746098802858606353819411043884763622405549579155673 : Int) * (1212691186805321298979884335099902993710009728959249964480145985972274720090680668288038898772334454682340610048424363124402059515068179536589285355547525120 : Int) = (9909379299725497565596676447890559002417540016824301793278954093322998858872906272809746098802858606353819411043884763622405549579155673 : Int) * 1 * 2425382373610642597959768670199805987420019457918499928960291971944549440181361336576077797544668909364681220096848726248804119030136359073178570711095050240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G028082F01LogY) * q11EdgeS002G028082F01LogP6) / ((1 : Rat) - (q11EdgeS002G028082F01LogY ^ 2)))) = N3.frac (9909379299725497565596676447890559002417540016824301793278954093322998858872906272809746098802858606353819411043884763622405549579155673) (1212691186805321298979884335099902993710009728959249964480145985972274720090680668288038898772334454682340610048424363124402059515068179536589285355547525120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G028082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G028082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G028082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G028082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1041666825871 : Int) * 549755813888 - (520833412935 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G028082F01LogUp - q11EdgeS002G028082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1041666825870 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (520833412935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1041666825870 : Int) = (1 : Int) * 1099511627776 * (520833412935 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G028082F01LogUp - q11EdgeS002G028082F01LogDown) / q11EdgeS002G028082F01LogDown) = N3.frac (1) (1041666825870) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7337612891693458714416214976231045002580898157820331542791049015579347563634112983555391684139620322007742027650961775121303778565575055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1212691186805321298979884335099902993710009728959249964480145985972274720090680668288038898772334454682340610048424363124402059515068179536589285355547525120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (771712573421568099350835485972665541451824372974068159214638354709629367330433152546933844673303743888762206394451867442801310600497932432374999771712061440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-396553651111725092654889978891069182088131487123920968850025923958796801924210261745992693127263997230358940975846924015350776678676632 : Int) * 1212691186805321298979884335099902993710009728959249964480145985972274720090680668288038898772334454682340610048424363124402059515068179536589285355547525120 - (9909379299725497565596676447890559002417540016824301793278954093322998858872906272809746098802858606353819411043884763622405549579155673 : Int) * 7337612891693458714416214976231045002580898157820331542791049015579347563634112983555391684139620322007742027650961775121303778565575055) * (771712573421568099350835485972665541451824372974068159214638354709629367330433152546933844673303743888762206394451867442801310600497932432374999771712061440 : Int) = (-41706402765616595446623190244835938403180175886671838848420638700092286395676596918271103913064690506778269068953498972029626062657139464972220005733082157 : Int) * 7337612891693458714416214976231045002580898157820331542791049015579347563634112983555391684139620322007742027650961775121303778565575055 * 1212691186805321298979884335099902993710009728959249964480145985972274720090680668288038898772334454682340610048424363124402059515068179536589285355547525120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082F01LogY) * q11EdgeS002G028082F01LogP6) / ((1 : Rat) - (q11EdgeS002G028082F01LogY ^ 2))))) = N3.frac (-41706402765616595446623190244835938403180175886671838848420638700092286395676596918271103913064690506778269068953498972029626062657139464972220005733082157) (771712573421568099350835485972665541451824372974068159214638354709629367330433152546933844673303743888762206394451867442801310600497932432374999771712061440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G028082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (771712573421568099350835485972665541451824372974068159214638354709629367330433152546933844673303743888762206394451867442801310600497932432374999771712061440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (73596246091992196974834011647478632111723363206297698899711451979601799710315051321690926043825506581188412322468935722618228015947144740331172921344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-41706402765616595446623190244835938403180175886671838848420638700092286395676596918271103913064690506778269068953498972029626062657139464972220005733082157 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 771712573421568099350835485972665541451824372974068159214638354709629367330433152546933844673303743888762206394451867442801310600497932432374999771712061440) * (73596246091992196974834011647478632111723363206297698899711451979601799710315051321690926043825506581188412322468935722618228015947144740331172921344000000000000000000000 : Int) = (200074689399114824709650012953572794178061636285046095237510314384645285207746099058562690348480213929544705176189949535133781469248890689291821915796114843452207110157667 : Int) * 771712573421568099350835485972665541451824372974068159214638354709629367330433152546933844673303743888762206394451867442801310600497932432374999771712061440 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082F01LogY) * q11EdgeS002G028082F01LogP6) / ((1 : Rat) - (q11EdgeS002G028082F01LogY ^ 2))))) + ((q11EdgeS002G028082F01LogK : Rat) * L2.lo)) = N3.frac (200074689399114824709650012953572794178061636285046095237510314384645285207746099058562690348480213929544705176189949535133781469248890689291821915796114843452207110157667) (73596246091992196974834011647478632111723363206297698899711451979601799710315051321690926043825506581188412322468935722618228015947144740331172921344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7337612891693458714416214976231045002580898157820331542791049015579347563634112983555391684139620322007742027650961775121303778565575055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1212691186805321298979884335099902993710009728959249964480145985972274720090680668288038898772334454682340610048424363124402059515068179536589285355547525120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1697767661527449818571838069139864191194013620542949950272204380361184608126952935603254458281268236555276854067794108374162883321095451351224999497766535168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-396553651111725092654889978891069182088131487123920968850025923958796801924210261745992693127263997230358940975846924015350776678676632 : Int) * 1212691186805321298979884335099902993710009728959249964480145985972274720090680668288038898772334454682340610048424363124402059515068179536589285355547525120 + (9909379299725497565596676447890559002417540016824301793278954093322998858872906272809746098802858606353819411043884763622405549579155673 : Int) * 7337612891693458714416214976231045002580898157820331542791049015579347563634112983555391684139620322007742027650961775121303778565575055) * (1697767661527449818571838069139864191194013620542949950272204380361184608126952935603254458281268236555276854067794108374162883321095451351224999497766535168 : Int) = (-91754086084356509954824756499407671303325692896584480259756293093094985049307441758892031803898181551044902875049693640674482986922829484796148473791144861 : Int) * 7337612891693458714416214976231045002580898157820331542791049015579347563634112983555391684139620322007742027650961775121303778565575055 * 1212691186805321298979884335099902993710009728959249964480145985972274720090680668288038898772334454682340610048424363124402059515068179536589285355547525120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082F01LogY) * q11EdgeS002G028082F01LogP6) / ((1 : Rat) - (q11EdgeS002G028082F01LogY ^ 2))))) = N3.frac (-91754086084356509954824756499407671303325692896584480259756293093094985049307441758892031803898181551044902875049693640674482986922829484796148473791144861) (1697767661527449818571838069139864191194013620542949950272204380361184608126952935603254458281268236555276854067794108374162883321095451351224999497766535168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1697767661527449818571838069139864191194013620542949950272204380361184608126952935603254458281268236555276854067794108374162883321095451351224999497766535168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1041666825870 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (314401418801379596031821864655530405776669188989435175976334144511330482986472765852454529311345969732458676679221131180400533948351009509486111018104913920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-91754086084356509954824756499407671303325692896584480259756293093094985049307441758892031803898181551044902875049693640674482986922829484796148473791144861 : Int) * 1041666825870 + (1 : Int) * 1697767661527449818571838069139864191194013620542949950272204380361184608126952935603254458281268236555276854067794108374162883321095451351224999497766535168) * (314401418801379596031821864655530405776669188989435175976334144511330482986472765852454529311345969732458676679221131180400533948351009509486111018104913920 : Int) = (-16991497422727158009047755611364337751791157291352036806253817371195585196135786976548303558573330117739717966673798795661874111572481360730075572696805699 : Int) * 1697767661527449818571838069139864191194013620542949950272204380361184608126952935603254458281268236555276854067794108374162883321095451351224999497766535168 * 1041666825870 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082F01LogY) * q11EdgeS002G028082F01LogP6) / ((1 : Rat) - (q11EdgeS002G028082F01LogY ^ 2))))) + ((q11EdgeS002G028082F01LogUp - q11EdgeS002G028082F01LogDown) / q11EdgeS002G028082F01LogDown)) = N3.frac (-16991497422727158009047755611364337751791157291352036806253817371195585196135786976548303558573330117739717966673798795661874111572481360730075572696805699) (314401418801379596031821864655530405776669188989435175976334144511330482986472765852454529311345969732458676679221131180400533948351009509486111018104913920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G028082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (314401418801379596031821864655530405776669188989435175976334144511330482986472765852454529311345969732458676679221131180400533948351009509486111018104913920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (29983655815256080249006449189713516786257666491454618070252813769467399881980206094022229128965947125669353168413270109214833636126614523838626004992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-16991497422727158009047755611364337751791157291352036806253817371195585196135786976548303558573330117739717966673798795661874111572481360730075572696805699 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 314401418801379596031821864655530405776669188989435175976334144511330482986472765852454529311345969732458676679221131180400533948351009509486111018104913920) * (29983655815256080249006449189713516786257666491454618070252813769467399881980206094022229128965947125669353168413270109214833636126614523838626004992000000000000000000000 : Int) = (81511910495964453631947051021877985652620262094726622182217675402856448678906594374087507158060601938248186567289077135556995345670315593854057868520358826922226190536749 : Int) * 314401418801379596031821864655530405776669188989435175976334144511330482986472765852454529311345969732458676679221131180400533948351009509486111018104913920 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082F01LogY) * q11EdgeS002G028082F01LogP6) / ((1 : Rat) - (q11EdgeS002G028082F01LogY ^ 2))))) + ((q11EdgeS002G028082F01LogUp - q11EdgeS002G028082F01LogDown) / q11EdgeS002G028082F01LogDown)) + ((q11EdgeS002G028082F01LogK : Rat) * L2.hi)) = N3.frac (81511910495964453631947051021877985652620262094726622182217675402856448678906594374087507158060601938248186567289077135556995345670315593854057868520358826922226190536749) (29983655815256080249006449189713516786257666491454618070252813769467399881980206094022229128965947125669353168413270109214833636126614523838626004992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (73596246091992196974834011647478632111723363206297698899711451979601799710315051321690926043825506581188412322468935722618228015947144740331172921344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2989071577686 : Int) * 73596246091992196974834011647478632111723363206297698899711451979601799710315051321690926043825506581188412322468935722618228015947144740331172921344000000000000000000000 ≤ (200074689399114824709650012953572794178061636285046095237510314384645285207746099058562690348480213929544705176189949535133781469248890689291821915796114843452207110157667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40124147671816684740853491467030624794831360635791043820665968976299477755648992911471369881384497290919204014447274891295193296845929193105374930787654949337387176558592 rfl
  have hInt115 : (200074689399114824709650012953572794178061636285046095237510314384645285207746099058562690348480213929544705176189949535133781469248890689291821915796114843452207110157667 : Int) * 1099511627776 < ((2989071577686 : Int)+1) * 73596246091992196974834011647478632111723363206297698899711451979601799710315051321690926043825506581188412322468935722618228015947144740331172921344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33472098420175512233980520180448007316892002570506655079045483003302321954666058410219556162441009290269208308021660831323034719101215547225797990556345050662612823441407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082F01LogY) * q11EdgeS002G028082F01LogP6) / ((1 : Rat) - (q11EdgeS002G028082F01LogY ^ 2))))) + ((q11EdgeS002G028082F01LogK : Rat) * L2.lo))) = N3.frac (2989071577686) 1099511627776 := root129_rdn_cert (2989071577686 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (29983655815256080249006449189713516786257666491454618070252813769467399881980206094022229128965947125669353168413270109214833636126614523838626004992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2989071577688 : Int)-1) * 29983655815256080249006449189713516786257666491454618070252813769467399881980206094022229128965947125669353168413270109214833636126614523838626004992000000000000000000000 < (81511910495964453631947051021877985652620262094726622182217675402856448678906594374087507158060601938248186567289077135556995345670315593854057868520358826922226190536749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18011898079390371573203801524116915261290722479708106900571972058902104949082587858412790554927915466305457083433787381409937981701164267937344571362770910720420137140223 rfl
  have hInt119 : (81511910495964453631947051021877985652620262094726622182217675402856448678906594374087507158060601938248186567289077135556995345670315593854057868520358826922226190536749 : Int) * 1099511627776 ≤ (2989071577688 : Int) * 29983655815256080249006449189713516786257666491454618070252813769467399881980206094022229128965947125669353168413270109214833636126614523838626004992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11971757735865708675802647665596601524966944011746511169680841710565294932897618235609438574038031659363896084979482727804895654425450255901281433629229089279579862859776 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082F01LogY) * q11EdgeS002G028082F01LogP6) / ((1 : Rat) - (q11EdgeS002G028082F01LogY ^ 2))))) + ((q11EdgeS002G028082F01LogUp - q11EdgeS002G028082F01LogDown) / q11EdgeS002G028082F01LogDown)) + ((q11EdgeS002G028082F01LogK : Rat) * L2.hi))) = N3.frac (2989071577688) 1099511627776 := root129_rup_cert (2989071577688 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G028082F01LogPositive.lo = N3.frac (1494535788843) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G028082F01LogPositive.hi = N3.frac (373633947211) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2989071577686 : Int) * 549755813888 = (1494535788843 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082F01LogY) * q11EdgeS002G028082F01LogP6) / ((1 : Rat) - (q11EdgeS002G028082F01LogY ^ 2))))) + ((q11EdgeS002G028082F01LogK : Rat) * L2.lo))) = q11EdgeS002G028082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2989071577688 : Int) * 137438953472 = (373633947211 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G028082F01LogY * q11EdgeS002G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082F01LogY) * q11EdgeS002G028082F01LogP6) / ((1 : Rat) - (q11EdgeS002G028082F01LogY ^ 2))))) + ((q11EdgeS002G028082F01LogUp - q11EdgeS002G028082F01LogDown) / q11EdgeS002G028082F01LogDown)) + ((q11EdgeS002G028082F01LogK : Rat) * L2.hi))) = q11EdgeS002G028082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G028082F01LogValue : QI := ⟨((1494535788843 : Rat) / 549755813888), ((373633947211 : Rat) / 137438953472)⟩
theorem q11EdgeS002G028082F01LogValue_exact : logI q11EdgeS002G028082F01LogArgument = q11EdgeS002G028082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G028082F01LogArgument q11EdgeS002G028082F01LogK q11EdgeS002G028082F01LogPositive q11EdgeS002G028082F01LogValue q11EdgeS002G028082F01LogK_exact q11EdgeS002G028082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F01LogArgument = N3.frac (93810457773082994808345185200118610454361) (6188740401847984058415342056634025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6188740401847984058415342056634025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6188740401847984058415342056634024999999 rfl
  have hInt7 : (0 : Int) * 6188740401847984058415342056634025000000 < (93810457773082994808345185200118610454361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93810457773082994808345185200118610454360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G028082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082F01LogPositive.lo = N3.frac (1494535788843) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G028082F01LogPositive.hi = N3.frac (373633947211) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G028082F01LogValue.lo = N3.frac (1494535788843) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G028082F01LogValue.hi = N3.frac (373633947211) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1494535788843 : Int) * 549755813888 = (1494535788843 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G028082F01LogPositive.lo = q11EdgeS002G028082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (373633947211 : Int) * 137438953472 = (373633947211 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G028082F01LogPositive.hi = q11EdgeS002G028082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G028082F01AtanMagnitude : Rat := ((305921180725102066981 : Rat) / 14922766393750000000)
def q11EdgeS002G028082F01AtanReduced : Rat := ((14922766393750000000 : Rat) / 305921180725102066981)
def q11EdgeS002G028082F01AtanRatio : Rat := ((14922766393750000000 : Rat) / 305921180725102066981)
def q11EdgeS002G028082F01AtanDown : Rat := ((53633929921 : Rat) / 1099511627776)
def q11EdgeS002G028082F01AtanUp : Rat := ((26816964961 : Rat) / 549755813888)
def q11EdgeS002G028082F01AtanIndex : Nat := 0
theorem q11EdgeS002G028082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G028082F01AtanArgument = q11EdgeS002G028082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G028082F01AtanArgument = N3.frac (305921180725102066981) (14922766393750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt5 : (0 : Int) * 14922766393750000000 ≤ (305921180725102066981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305921180725102066981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G028082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G028082F01AtanMagnitude = N3.frac (305921180725102066981) (14922766393750000000) := rfl
  have hInt8 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (305921180725102066981 : Int) * 14922766393750000000 = (305921180725102066981 : Int) * 14922766393750000000 := rfl
  have hBridge11 : q11EdgeS002G028082F01AtanArgument = q11EdgeS002G028082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G028082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G028082F01AtanMagnitude = q11EdgeS002G028082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G028082F01AtanMagnitude = N3.frac (305921180725102066981) (14922766393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt5 : (1 : Int) * 14922766393750000000 < (305921180725102066981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290998414331352066980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G028082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (305921180725102066981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (305921180725102066981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14922766393750000000 * (305921180725102066981 : Int) = (14922766393750000000 : Int) * 1 * (305921180725102066981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G028082F01AtanMagnitude) = N3.frac (14922766393750000000) (305921180725102066981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G028082F01AtanReduced = N3.frac (14922766393750000000) (305921180725102066981) := rfl
  have hInt14 : (305921180725102066981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (305921180725102066981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14922766393750000000 : Int) * 305921180725102066981 = (14922766393750000000 : Int) * 305921180725102066981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G028082F01AtanMagnitude) = q11EdgeS002G028082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G028082F01AtanIndex_exact : atIdx q11EdgeS002G028082F01AtanReduced = q11EdgeS002G028082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G028082F01AtanReduced = N3.frac (14922766393750000000) (305921180725102066981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (305921180725102066981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305921180725102066980 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (14922766393750000000 : Int) * 8 < (1 : Int) * 305921180725102066981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186539049575102066980 rfl
  have hBridge13 : q11EdgeS002G028082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G028082F01AtanIndex]
theorem q11EdgeS002G028082F01AtanRatio_exact : (q11EdgeS002G028082F01AtanReduced - (q11EdgeS002G028082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G028082F01AtanReduced * ((q11EdgeS002G028082F01AtanIndex : Rat) / 4)) = q11EdgeS002G028082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G028082F01AtanReduced = N3.frac (14922766393750000000) (305921180725102066981) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G028082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G028082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G028082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G028082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (305921180725102066981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (305921180725102066981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14922766393750000000 : Int) * 1 - (0 : Int) * 305921180725102066981) * (305921180725102066981 : Int) = (14922766393750000000 : Int) * 305921180725102066981 * 1 := rfl
  have hBridge16 : (q11EdgeS002G028082F01AtanReduced - ((q11EdgeS002G028082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (14922766393750000000) (305921180725102066981) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (305921180725102066981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14922766393750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 305921180725102066981 * 1 := rfl
  have hBridge22 : (q11EdgeS002G028082F01AtanReduced * ((q11EdgeS002G028082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G028082F01AtanReduced * ((q11EdgeS002G028082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (305921180725102066981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (305921180725102066981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14922766393750000000 : Int) * 1 * (305921180725102066981 : Int) = (14922766393750000000 : Int) * 305921180725102066981 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082F01AtanReduced - ((q11EdgeS002G028082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082F01AtanReduced * ((q11EdgeS002G028082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14922766393750000000) (305921180725102066981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G028082F01AtanRatio = N3.frac (14922766393750000000) (305921180725102066981) := rfl
  have hInt35 : (305921180725102066981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (305921180725102066981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14922766393750000000 : Int) * 305921180725102066981 = (14922766393750000000 : Int) * 305921180725102066981 := rfl
  have hBridge38 : ((q11EdgeS002G028082F01AtanReduced - ((q11EdgeS002G028082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082F01AtanReduced * ((q11EdgeS002G028082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G028082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G028082F01AtanDown_exact : rdn q11EdgeS002G028082F01AtanRatio = q11EdgeS002G028082F01AtanDown := by
  have hBridge1 : q11EdgeS002G028082F01AtanRatio = N3.frac (14922766393750000000) (305921180725102066981) := rfl
  have hInt2 : 0 < (305921180725102066981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (53633929921 : Int) * 305921180725102066981 ≤ (14922766393750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153351626768797961499 rfl
  have hInt4 : (14922766393750000000 : Int) * 1099511627776 < ((53633929921 : Int)+1) * 305921180725102066981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152569553956304105481 rfl
  have hBridge5 : (rdn q11EdgeS002G028082F01AtanRatio) = N3.frac (53633929921) 1099511627776 := root129_rdn_cert (53633929921 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082F01AtanDown = N3.frac (53633929921) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53633929921 : Int) * 1099511627776 = (53633929921 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G028082F01AtanRatio) = q11EdgeS002G028082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G028082F01AtanUp_exact : rup q11EdgeS002G028082F01AtanRatio = q11EdgeS002G028082F01AtanUp := by
  have hBridge1 : q11EdgeS002G028082F01AtanRatio = N3.frac (14922766393750000000) (305921180725102066981) := rfl
  have hInt2 : 0 < (305921180725102066981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((53633929922 : Int)-1) * 305921180725102066981 < (14922766393750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153351626768797961498 rfl
  have hInt4 : (14922766393750000000 : Int) * 1099511627776 ≤ (53633929922 : Int) * 305921180725102066981 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152569553956304105482 rfl
  have hBridge5 : (rup q11EdgeS002G028082F01AtanRatio) = N3.frac (53633929922) 1099511627776 := root129_rup_cert (53633929922 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082F01AtanUp = N3.frac (26816964961) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53633929922 : Int) * 549755813888 = (26816964961 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G028082F01AtanRatio) = q11EdgeS002G028082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G028082F01AtanH0 : Rat := ((812764471533991955869576882471745869858512061087145594047359231002351586564359101258285152134092209877067676254162867956463 : Rat) / (315 * 2 ^ 400))
def q11EdgeS002G028082F01AtanH1 : Rat := ((223958983882211206958876223383752214096062143226574761893445369754415258958369791715988551055607697 : Rat) / (315 * 2 ^ 320))
def q11EdgeS002G028082F01AtanH2 : Rat := ((111122527627092182763470933113817478638825211936927931911962717157630215663 : Rat) / (315 * 2 ^ 240))
def q11EdgeS002G028082F01AtanH3 : Rat := ((13129218969243839270461727692880021304633954057245 : Rat) / (63 * 2 ^ 160))
def q11EdgeS002G028082F01AtanH4 : Rat := ((1206572239073816751833797 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G028082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082F01AtanP1 : Rat := ((2876598438770739066241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G028082F01AtanP2 : Rat := ((8274818577938253432702916971346048585870081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G028082F01AtanP3 : Rat := ((23803330202408287029035158011493593278838189115492002736479035521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G028082F01AtanP4 : Rat := ((68472622497792058799608552857144526213851695693858476097452995095871984823527810946561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G028082F01AtanP5 : Rat := ((196968238975686819918778858643697644612448706596253021554132583936961150949900932474993822248165203490147201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G028082F01AtanP6 : Rat := ((566598528724882542742801553527733780008464319078031518901902354619973331667453231702529998005953604367503967100175845942379741441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G028082F01AtanH6_exact : hsum (-q11EdgeS002G028082F01AtanDown ^ 2) 6 0 = q11EdgeS002G028082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G028082F01AtanDown = N3.frac (53633929921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53633929921 : Int) * (53633929921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2876598438770739066241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F01AtanDown ^ 2) = (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) := pow_two q11EdgeS002G028082F01AtanDown
  have hBridge8 : (q11EdgeS002G028082F01AtanDown ^ 2) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F01AtanDown ^ 2)) = N3.frac (-2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G028082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G028082F01AtanH5_exact : hsum (-q11EdgeS002G028082F01AtanDown ^ 2) 5 1 = q11EdgeS002G028082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G028082F01AtanDown = N3.frac (53633929921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53633929921 : Int) * (53633929921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2876598438770739066241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F01AtanDown ^ 2) = (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) := pow_two q11EdgeS002G028082F01AtanDown
  have hBridge8 : (q11EdgeS002G028082F01AtanDown ^ 2) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F01AtanDown ^ 2)) = N3.frac (-2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2876598438770739066241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F01AtanDown ^ 2)) * q11EdgeS002G028082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082F01AtanDown ^ 2)) * q11EdgeS002G028082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082F01AtanDown ^ 2)) * q11EdgeS002G028082F01AtanH6)) = q11EdgeS002G028082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F01AtanDown ^ 2) 5 0 q11EdgeS002G028082F01AtanH6 q11EdgeS002G028082F01AtanH5 q11EdgeS002G028082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b02a207598505b77 : q11EdgeS002G028082F01AtanH4 = N3.frac (1206572239073816751833797) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G028082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F01AtanH4_exact : hsum (-q11EdgeS002G028082F01AtanDown ^ 2) 4 2 = q11EdgeS002G028082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G028082F01AtanDown = N3.frac (53633929921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53633929921 : Int) * (53633929921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2876598438770739066241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F01AtanDown ^ 2) = (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) := pow_two q11EdgeS002G028082F01AtanDown
  have hBridge8 : (q11EdgeS002G028082F01AtanDown ^ 2) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F01AtanDown ^ 2)) = N3.frac (-2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F01AtanH4 = N3.frac (1206572239073816751833797) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b02a207598505b77
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2876598438770739066241 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-261508948979158096931 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F01AtanDown ^ 2)) * q11EdgeS002G028082F01AtanH5) = N3.frac (-261508948979158096931) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-261508948979158096931 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1206572239073816751833797 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082F01AtanDown ^ 2)) * q11EdgeS002G028082F01AtanH5)) = N3.frac (1206572239073816751833797) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1206572239073816751833797 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1206572239073816751833797 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082F01AtanDown ^ 2)) * q11EdgeS002G028082F01AtanH5)) = q11EdgeS002G028082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F01AtanDown ^ 2) 4 1 q11EdgeS002G028082F01AtanH5 q11EdgeS002G028082F01AtanH4 q11EdgeS002G028082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9bdbf74222560692 : q11EdgeS002G028082F01AtanH3 = N3.frac (13129218969243839270461727692880021304633954057245) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G028082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F01AtanH3_exact : hsum (-q11EdgeS002G028082F01AtanDown ^ 2) 3 3 = q11EdgeS002G028082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G028082F01AtanDown = N3.frac (53633929921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53633929921 : Int) * (53633929921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2876598438770739066241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F01AtanDown ^ 2) = (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) := pow_two q11EdgeS002G028082F01AtanDown
  have hBridge8 : (q11EdgeS002G028082F01AtanDown ^ 2) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F01AtanDown ^ 2)) = N3.frac (-2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F01AtanH3 = N3.frac (13129218969243839270461727692880021304633954057245) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9bdbf74222560692
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F01AtanH4 = N3.frac (1206572239073816751833797) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b02a207598505b77
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2876598438770739066241 : Int) * (1206572239073816751833797 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-3470823819183856195919400223789410324205547077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F01AtanDown ^ 2)) * q11EdgeS002G028082F01AtanH4) = N3.frac (-3470823819183856195919400223789410324205547077) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-3470823819183856195919400223789410324205547077 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13129218969243839270461727692880021304633954057245 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082F01AtanDown ^ 2)) * q11EdgeS002G028082F01AtanH4)) = N3.frac (13129218969243839270461727692880021304633954057245) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13129218969243839270461727692880021304633954057245 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13129218969243839270461727692880021304633954057245 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082F01AtanDown ^ 2)) * q11EdgeS002G028082F01AtanH4)) = q11EdgeS002G028082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F01AtanDown ^ 2) 3 2 q11EdgeS002G028082F01AtanH4 q11EdgeS002G028082F01AtanH3 q11EdgeS002G028082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d2df7275ad8fc341 : q11EdgeS002G028082F01AtanH2 = N3.frac (111122527627092182763470933113817478638825211936927931911962717157630215663) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G028082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F01AtanH2_exact : hsum (-q11EdgeS002G028082F01AtanDown ^ 2) 2 4 = q11EdgeS002G028082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G028082F01AtanDown = N3.frac (53633929921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53633929921 : Int) * (53633929921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2876598438770739066241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F01AtanDown ^ 2) = (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) := pow_two q11EdgeS002G028082F01AtanDown
  have hBridge8 : (q11EdgeS002G028082F01AtanDown ^ 2) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F01AtanDown ^ 2)) = N3.frac (-2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F01AtanH2 = N3.frac (111122527627092182763470933113817478638825211936927931911962717157630215663) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d2df7275ad8fc341
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F01AtanH3 = N3.frac (13129218969243839270461727692880021304633954057245) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9bdbf74222560692
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-2876598438770739066241 : Int) * (13129218969243839270461727692880021304633954057245 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-37767490789206000055361886597277571661254713247212489939694704760966045 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F01AtanDown ^ 2)) * q11EdgeS002G028082F01AtanH3) = N3.frac (-37767490789206000055361886597277571661254713247212489939694704760966045) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-37767490789206000055361886597277571661254713247212489939694704760966045 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111122527627092182763470933113817478638825211936927931911962717157630215663 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082F01AtanDown ^ 2)) * q11EdgeS002G028082F01AtanH3)) = N3.frac (111122527627092182763470933113817478638825211936927931911962717157630215663) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111122527627092182763470933113817478638825211936927931911962717157630215663 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111122527627092182763470933113817478638825211936927931911962717157630215663 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082F01AtanDown ^ 2)) * q11EdgeS002G028082F01AtanH3)) = q11EdgeS002G028082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F01AtanDown ^ 2) 2 3 q11EdgeS002G028082F01AtanH3 q11EdgeS002G028082F01AtanH2 q11EdgeS002G028082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_360028ed3826c689 : q11EdgeS002G028082F01AtanH1 = N3.frac (223958983882211206958876223383752214096062143226574761893445369754415258958369791715988551055607697) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G028082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F01AtanH1_exact : hsum (-q11EdgeS002G028082F01AtanDown ^ 2) 1 5 = q11EdgeS002G028082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G028082F01AtanDown = N3.frac (53633929921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53633929921 : Int) * (53633929921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2876598438770739066241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F01AtanDown ^ 2) = (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) := pow_two q11EdgeS002G028082F01AtanDown
  have hBridge8 : (q11EdgeS002G028082F01AtanDown ^ 2) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F01AtanDown ^ 2)) = N3.frac (-2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F01AtanH1 = N3.frac (223958983882211206958876223383752214096062143226574761893445369754415258958369791715988551055607697) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_360028ed3826c689
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F01AtanH2 = N3.frac (111122527627092182763470933113817478638825211936927931911962717157630215663) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d2df7275ad8fc341
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-2876598438770739066241 : Int) * (111122527627092182763470933113817478638825211936927931911962717157630215663 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-319654889484351692601055764050757937221831620873778950993999066917812248597466036422468072732783 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F01AtanDown ^ 2)) * q11EdgeS002G028082F01AtanH2) = N3.frac (-319654889484351692601055764050757937221831620873778950993999066917812248597466036422468072732783) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-319654889484351692601055764050757937221831620873778950993999066917812248597466036422468072732783 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223958983882211206958876223383752214096062143226574761893445369754415258958369791715988551055607697 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082F01AtanDown ^ 2)) * q11EdgeS002G028082F01AtanH2)) = N3.frac (223958983882211206958876223383752214096062143226574761893445369754415258958369791715988551055607697) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223958983882211206958876223383752214096062143226574761893445369754415258958369791715988551055607697 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223958983882211206958876223383752214096062143226574761893445369754415258958369791715988551055607697 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082F01AtanDown ^ 2)) * q11EdgeS002G028082F01AtanH2)) = q11EdgeS002G028082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F01AtanDown ^ 2) 1 4 q11EdgeS002G028082F01AtanH2 q11EdgeS002G028082F01AtanH1 q11EdgeS002G028082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ede1bba29c29f061 : q11EdgeS002G028082F01AtanH0 = N3.frac (812764471533991955869576882471745869858512061087145594047359231002351586564359101258285152134092209877067676254162867956463) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G028082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F01AtanH0_exact : hsum (-q11EdgeS002G028082F01AtanDown ^ 2) 0 6 = q11EdgeS002G028082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G028082F01AtanDown = N3.frac (53633929921) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53633929921 : Int) * (53633929921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2876598438770739066241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F01AtanDown ^ 2) = (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) := pow_two q11EdgeS002G028082F01AtanDown
  have hBridge8 : (q11EdgeS002G028082F01AtanDown ^ 2) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F01AtanDown ^ 2)) = N3.frac (-2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F01AtanH0 = N3.frac (812764471533991955869576882471745869858512061087145594047359231002351586564359101258285152134092209877067676254162867956463) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ede1bba29c29f061
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F01AtanH1 = N3.frac (223958983882211206958876223383752214096062143226574761893445369754415258958369791715988551055607697) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_360028ed3826c689
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-2876598438770739066241 : Int) * (223958983882211206958876223383752214096062143226574761893445369754415258958369791715988551055607697 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-644240063384249872037656709202870555345263654059812494298466307952414370945875050053134149151207025241822917252592456977 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F01AtanDown ^ 2)) * q11EdgeS002G028082F01AtanH1) = N3.frac (-644240063384249872037656709202870555345263654059812494298466307952414370945875050053134149151207025241822917252592456977) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-644240063384249872037656709202870555345263654059812494298466307952414370945875050053134149151207025241822917252592456977 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (812764471533991955869576882471745869858512061087145594047359231002351586564359101258285152134092209877067676254162867956463 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082F01AtanDown ^ 2)) * q11EdgeS002G028082F01AtanH1)) = N3.frac (812764471533991955869576882471745869858512061087145594047359231002351586564359101258285152134092209877067676254162867956463) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (812764471533991955869576882471745869858512061087145594047359231002351586564359101258285152134092209877067676254162867956463 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (812764471533991955869576882471745869858512061087145594047359231002351586564359101258285152134092209877067676254162867956463 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082F01AtanDown ^ 2)) * q11EdgeS002G028082F01AtanH1)) = q11EdgeS002G028082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F01AtanDown ^ 2) 0 5 q11EdgeS002G028082F01AtanH1 q11EdgeS002G028082F01AtanH0 q11EdgeS002G028082F01AtanH1_exact hBridge33
theorem q11EdgeS002G028082F01AtanP0_exact : (q11EdgeS002G028082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G028082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G028082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a3aebaba071a6297 : q11EdgeS002G028082F01AtanP1 = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G028082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F01AtanP1_exact : (q11EdgeS002G028082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G028082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G028082F01AtanP1 = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a3aebaba071a6297
  have hBridge2 : q11EdgeS002G028082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082F01AtanDown = N3.frac (53633929921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53633929921 : Int) * (53633929921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2876598438770739066241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F01AtanDown ^ 2) = (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) := pow_two q11EdgeS002G028082F01AtanDown
  have hBridge10 : (q11EdgeS002G028082F01AtanDown ^ 2) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2876598438770739066241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2876598438770739066241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F01AtanP0 * (q11EdgeS002G028082F01AtanDown ^ 2)) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2876598438770739066241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2876598438770739066241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F01AtanP0 * (q11EdgeS002G028082F01AtanDown ^ 2)) = q11EdgeS002G028082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F01AtanDown ^ 2) 0 q11EdgeS002G028082F01AtanP0 q11EdgeS002G028082F01AtanP1 q11EdgeS002G028082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e65d5ca5492e7780 : q11EdgeS002G028082F01AtanP2 = N3.frac (8274818577938253432702916971346048585870081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G028082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F01AtanP2_exact : (q11EdgeS002G028082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G028082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G028082F01AtanP2 = N3.frac (8274818577938253432702916971346048585870081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e65d5ca5492e7780
  have hBridge2 : q11EdgeS002G028082F01AtanP1 = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a3aebaba071a6297
  have hBridge3 : q11EdgeS002G028082F01AtanDown = N3.frac (53633929921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53633929921 : Int) * (53633929921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2876598438770739066241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F01AtanDown ^ 2) = (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) := pow_two q11EdgeS002G028082F01AtanDown
  have hBridge10 : (q11EdgeS002G028082F01AtanDown ^ 2) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2876598438770739066241 : Int) * (2876598438770739066241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (8274818577938253432702916971346048585870081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F01AtanP1 * (q11EdgeS002G028082F01AtanDown ^ 2)) = N3.frac (8274818577938253432702916971346048585870081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8274818577938253432702916971346048585870081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (8274818577938253432702916971346048585870081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F01AtanP1 * (q11EdgeS002G028082F01AtanDown ^ 2)) = q11EdgeS002G028082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F01AtanDown ^ 2) 1 q11EdgeS002G028082F01AtanP1 q11EdgeS002G028082F01AtanP2 q11EdgeS002G028082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_97daec63fd150c74 : q11EdgeS002G028082F01AtanP3 = N3.frac (23803330202408287029035158011493593278838189115492002736479035521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G028082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F01AtanP3_exact : (q11EdgeS002G028082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G028082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G028082F01AtanP3 = N3.frac (23803330202408287029035158011493593278838189115492002736479035521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97daec63fd150c74
  have hBridge2 : q11EdgeS002G028082F01AtanP2 = N3.frac (8274818577938253432702916971346048585870081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e65d5ca5492e7780
  have hBridge3 : q11EdgeS002G028082F01AtanDown = N3.frac (53633929921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53633929921 : Int) * (53633929921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2876598438770739066241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F01AtanDown ^ 2) = (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) := pow_two q11EdgeS002G028082F01AtanDown
  have hBridge10 : (q11EdgeS002G028082F01AtanDown ^ 2) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8274818577938253432702916971346048585870081 : Int) * (2876598438770739066241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (23803330202408287029035158011493593278838189115492002736479035521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F01AtanP2 * (q11EdgeS002G028082F01AtanDown ^ 2)) = N3.frac (23803330202408287029035158011493593278838189115492002736479035521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23803330202408287029035158011493593278838189115492002736479035521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (23803330202408287029035158011493593278838189115492002736479035521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F01AtanP2 * (q11EdgeS002G028082F01AtanDown ^ 2)) = q11EdgeS002G028082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F01AtanDown ^ 2) 2 q11EdgeS002G028082F01AtanP2 q11EdgeS002G028082F01AtanP3 q11EdgeS002G028082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_59a02cd6bc5ec7d6 : q11EdgeS002G028082F01AtanP4 = N3.frac (68472622497792058799608552857144526213851695693858476097452995095871984823527810946561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G028082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F01AtanP4_exact : (q11EdgeS002G028082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G028082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G028082F01AtanP4 = N3.frac (68472622497792058799608552857144526213851695693858476097452995095871984823527810946561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_59a02cd6bc5ec7d6
  have hBridge2 : q11EdgeS002G028082F01AtanP3 = N3.frac (23803330202408287029035158011493593278838189115492002736479035521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97daec63fd150c74
  have hBridge3 : q11EdgeS002G028082F01AtanDown = N3.frac (53633929921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53633929921 : Int) * (53633929921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2876598438770739066241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F01AtanDown ^ 2) = (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) := pow_two q11EdgeS002G028082F01AtanDown
  have hBridge10 : (q11EdgeS002G028082F01AtanDown ^ 2) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23803330202408287029035158011493593278838189115492002736479035521 : Int) * (2876598438770739066241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (68472622497792058799608552857144526213851695693858476097452995095871984823527810946561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F01AtanP3 * (q11EdgeS002G028082F01AtanDown ^ 2)) = N3.frac (68472622497792058799608552857144526213851695693858476097452995095871984823527810946561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68472622497792058799608552857144526213851695693858476097452995095871984823527810946561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (68472622497792058799608552857144526213851695693858476097452995095871984823527810946561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F01AtanP3 * (q11EdgeS002G028082F01AtanDown ^ 2)) = q11EdgeS002G028082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F01AtanDown ^ 2) 3 q11EdgeS002G028082F01AtanP3 q11EdgeS002G028082F01AtanP4 q11EdgeS002G028082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4bb5c1672c89e8dd : q11EdgeS002G028082F01AtanP5 = N3.frac (196968238975686819918778858643697644612448706596253021554132583936961150949900932474993822248165203490147201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G028082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F01AtanP5_exact : (q11EdgeS002G028082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G028082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G028082F01AtanP5 = N3.frac (196968238975686819918778858643697644612448706596253021554132583936961150949900932474993822248165203490147201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4bb5c1672c89e8dd
  have hBridge2 : q11EdgeS002G028082F01AtanP4 = N3.frac (68472622497792058799608552857144526213851695693858476097452995095871984823527810946561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_59a02cd6bc5ec7d6
  have hBridge3 : q11EdgeS002G028082F01AtanDown = N3.frac (53633929921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53633929921 : Int) * (53633929921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2876598438770739066241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F01AtanDown ^ 2) = (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) := pow_two q11EdgeS002G028082F01AtanDown
  have hBridge10 : (q11EdgeS002G028082F01AtanDown ^ 2) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68472622497792058799608552857144526213851695693858476097452995095871984823527810946561 : Int) * (2876598438770739066241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (196968238975686819918778858643697644612448706596253021554132583936961150949900932474993822248165203490147201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F01AtanP4 * (q11EdgeS002G028082F01AtanDown ^ 2)) = N3.frac (196968238975686819918778858643697644612448706596253021554132583936961150949900932474993822248165203490147201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (196968238975686819918778858643697644612448706596253021554132583936961150949900932474993822248165203490147201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (196968238975686819918778858643697644612448706596253021554132583936961150949900932474993822248165203490147201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F01AtanP4 * (q11EdgeS002G028082F01AtanDown ^ 2)) = q11EdgeS002G028082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F01AtanDown ^ 2) 4 q11EdgeS002G028082F01AtanP4 q11EdgeS002G028082F01AtanP5 q11EdgeS002G028082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_93a04866422f4b33 : q11EdgeS002G028082F01AtanP6 = N3.frac (566598528724882542742801553527733780008464319078031518901902354619973331667453231702529998005953604367503967100175845942379741441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G028082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F01AtanP6_exact : (q11EdgeS002G028082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G028082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G028082F01AtanP6 = N3.frac (566598528724882542742801553527733780008464319078031518901902354619973331667453231702529998005953604367503967100175845942379741441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_93a04866422f4b33
  have hBridge2 : q11EdgeS002G028082F01AtanP5 = N3.frac (196968238975686819918778858643697644612448706596253021554132583936961150949900932474993822248165203490147201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4bb5c1672c89e8dd
  have hBridge3 : q11EdgeS002G028082F01AtanDown = N3.frac (53633929921) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53633929921 : Int) * (53633929921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2876598438770739066241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F01AtanDown ^ 2) = (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanDown) := pow_two q11EdgeS002G028082F01AtanDown
  have hBridge10 : (q11EdgeS002G028082F01AtanDown ^ 2) = N3.frac (2876598438770739066241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (196968238975686819918778858643697644612448706596253021554132583936961150949900932474993822248165203490147201 : Int) * (2876598438770739066241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (566598528724882542742801553527733780008464319078031518901902354619973331667453231702529998005953604367503967100175845942379741441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F01AtanP5 * (q11EdgeS002G028082F01AtanDown ^ 2)) = N3.frac (566598528724882542742801553527733780008464319078031518901902354619973331667453231702529998005953604367503967100175845942379741441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (566598528724882542742801553527733780008464319078031518901902354619973331667453231702529998005953604367503967100175845942379741441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (566598528724882542742801553527733780008464319078031518901902354619973331667453231702529998005953604367503967100175845942379741441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F01AtanP5 * (q11EdgeS002G028082F01AtanDown ^ 2)) = q11EdgeS002G028082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F01AtanDown ^ 2) 5 q11EdgeS002G028082F01AtanP5 q11EdgeS002G028082F01AtanP6 q11EdgeS002G028082F01AtanP5_exact hBridge19
def q11EdgeS002G028082F01AtanSeries : QI := ⟨((52699195371601153820859042648648357298964676982846546077429716577520330406614289153120740764381184988970509942191663638239165412099043538218785348797501186393 : Rat) / (315 * 2 ^ 520)), ((52699195372584506086901706607102417768421413518644619781491938493416292826642834297133610184786644840469028514222299519785670015111276733004451277324131851943 : Rat) / (315 * 2 ^ 520))⟩
def q11EdgeS002G028082F01AtanShifted : QI := ⟨((52699195371601153820859042648648357298964676982846546077429716577520330406614289153120740764381184988970509942191663638239165412099043538218785348797501186393 : Rat) / (315 * 2 ^ 520)), ((52699195372584506086901706607102417768421413518644619781491938493416292826642834297133610184786644840469028514222299519785670015111276733004451277324131851943 : Rat) / (315 * 2 ^ 520))⟩
def q11EdgeS002G028082F01AtanPositive : QI := ⟨((31388371258761313367457678131224923671755504913576653966688148819339476388845090518813648043242912103417918774456939061293389151798345371581972017542316274292704366394596149 : Rat) / (6008148193359375 * 2 ^ 520)), ((31388371258780069323562885424083179356035995472488448073413114910776984312542117441385240081918813783268402369142522773748969394875299724351631050250987987598223509447255243 : Rat) / (6008148193359375 * 2 ^ 520))⟩
def q11EdgeS002G028082F01AtanValue : QI := ⟨((209189671959 : Rat) / 137438953472), ((836758687837 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_430632d725efa981 : q11EdgeS002G028082F01AtanSeries.lo = N3.frac (52699195371601153820859042648648357298964676982846546077429716577520330406614289153120740764381184988970509942191663638239165412099043538218785348797501186393) (((315 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a78c678fbbe3813 : q11EdgeS002G028082F01AtanSeries.hi = N3.frac (52699195372584506086901706607102417768421413518644619781491938493416292826642834297133610184786644840469028514222299519785670015111276733004451277324131851943) (((315 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F01AtanSeries_exact : atser q11EdgeS002G028082F01AtanRatio = q11EdgeS002G028082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G028082F01AtanRatio q11EdgeS002G028082F01AtanDown q11EdgeS002G028082F01AtanUp q11EdgeS002G028082F01AtanH0 q11EdgeS002G028082F01AtanP6 q11EdgeS002G028082F01AtanSeries
    q11EdgeS002G028082F01AtanDown_exact q11EdgeS002G028082F01AtanUp_exact q11EdgeS002G028082F01AtanH0_exact q11EdgeS002G028082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F01AtanDown = N3.frac (53633929921) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G028082F01AtanUp = N3.frac (26816964961) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G028082F01AtanH0 = N3.frac (812764471533991955869576882471745869858512061087145594047359231002351586564359101258285152134092209877067676254162867956463) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ede1bba29c29f061
  have hBridge7 : q11EdgeS002G028082F01AtanP6 = N3.frac (566598528724882542742801553527733780008464319078031518901902354619973331667453231702529998005953604367503967100175845942379741441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_93a04866422f4b33
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (53633929921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53633929921 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G028082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (53633929921 : Int) * (812764471533991955869576882471745869858512061087145594047359231002351586564359101258285152134092209877067676254162867956463 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (43591752708532723930486611130411271246512622069681237865059979750692575579996001193165408770194725179498671773190087044497313021029423 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanH0) = N3.frac (43591752708532723930486611130411271246512622069681237865059979750692575579996001193165408770194725179498671773190087044497313021029423) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (53633929921 : Int) * (566598528724882542742801553527733780008464319078031518901902354619973331667453231702529998005953604367503967100175845942379741441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (30388905782972055786423705649116403886918406076260125815413817761272540257541076705678469431451585357424067301140320908050487256416693556161 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanP6) = N3.frac (30388905782972055786423705649116403886918406076260125815413817761272540257541076705678469431451585357424067301140320908050487256416693556161) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (30388905782972055786423705649116403886918406076260125815413817761272540257541076705678469431451585357424067301140320908050487256416693556161 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2337608137151696598955669665316646452839877390481548139647216750867118481349313592744497648573198873648005177010793916003883635108976427397 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanP6) / (13 : Rat)) = N3.frac (2337608137151696598955669665316646452839877390481548139647216750867118481349313592744497648573198873648005177010793916003883635108976427397) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : ((43591752708532723930486611130411271246512622069681237865059979750692575579996001193165408770194725179498671773190087044497313021029423 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (2337608137151696598955669665316646452839877390481548139647216750867118481349313592744497648573198873648005177010793916003883635108976427397 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((315 * 2 ^ 520 : Nat) : Int) : Int) = (52699195371601153820859042648648357298964676982846546077429716577520330406614289153120740764381184988970509942191663638239165412099043538218785348797501186393 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanH0) - ((q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanP6) / (13 : Rat))) = N3.frac (52699195371601153820859042648648357298964676982846546077429716577520330406614289153120740764381184988970509942191663638239165412099043538218785348797501186393) (((315 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt37 : ((43591752708532723930486611130411271246512622069681237865059979750692575579996001193165408770194725179498671773190087044497313021029423 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (2337608137151696598955669665316646452839877390481548139647216750867118481349313592744497648573198873648005177010793916003883635108976427397 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((315 * 2 ^ 520 : Nat) : Int) : Int) = (52699195371601155293552169054217214641036566132333811366552472580895658384360842199405384014448748418004028543306954036482426928899210620665475467452650446503 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanH0) + ((q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanP6) / (13 : Rat))) = N3.frac (52699195371601155293552169054217214641036566132333811366552472580895658384360842199405384014448748418004028543306954036482426928899210620665475467452650446503) (((315 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((26816964961 : Int) * 1099511627776 - (53633929921 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G028082F01AtanUp - q11EdgeS002G028082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt47 : ((52699195371601155293552169054217214641036566132333811366552472580895658384360842199405384014448748418004028543306954036482426928899210620665475467452650446503 : Int) * 1099511627776 + (1 : Int) * ((315 * 2 ^ 520 : Nat) : Int)) * (((315 * 2 ^ 520 : Nat) : Int) : Int) = (52699195372584506086901706607102417768421413518644619781491938493416292826642834297133610184786644840469028514222299519785670015111276733004451277324131851943 : Int) * ((315 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanH0) + ((q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G028082F01AtanUp - q11EdgeS002G028082F01AtanDown)) = N3.frac (52699195372584506086901706607102417768421413518644619781491938493416292826642834297133610184786644840469028514222299519785670015111276733004451277324131851943) (((315 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G028082F01AtanSeries.lo = N3.frac (52699195371601153820859042648648357298964676982846546077429716577520330406614289153120740764381184988970509942191663638239165412099043538218785348797501186393) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_430632d725efa981
  have hBridge52 : q11EdgeS002G028082F01AtanSeries.hi = N3.frac (52699195372584506086901706607102417768421413518644619781491938493416292826642834297133610184786644840469028514222299519785670015111276733004451277324131851943) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a78c678fbbe3813
  have hInt53 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt54 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt55 : (52699195371601153820859042648648357298964676982846546077429716577520330406614289153120740764381184988970509942191663638239165412099043538218785348797501186393 : Int) * ((315 * 2 ^ 520 : Nat) : Int) = (52699195371601153820859042648648357298964676982846546077429716577520330406614289153120740764381184988970509942191663638239165412099043538218785348797501186393 : Int) * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanH0) - ((q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanP6) / (13 : Rat))) = q11EdgeS002G028082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt58 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt59 : (52699195372584506086901706607102417768421413518644619781491938493416292826642834297133610184786644840469028514222299519785670015111276733004451277324131851943 : Int) * ((315 * 2 ^ 520 : Nat) : Int) = (52699195372584506086901706607102417768421413518644619781491938493416292826642834297133610184786644840469028514222299519785670015111276733004451277324131851943 : Int) * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanH0) + ((q11EdgeS002G028082F01AtanDown * q11EdgeS002G028082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G028082F01AtanUp - q11EdgeS002G028082F01AtanDown)) = q11EdgeS002G028082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cda50bd219d969b2 : q11EdgeS002G028082F01AtanShifted.lo = N3.frac (52699195371601153820859042648648357298964676982846546077429716577520330406614289153120740764381184988970509942191663638239165412099043538218785348797501186393) (((315 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bdd535433117b0b5 : q11EdgeS002G028082F01AtanShifted.hi = N3.frac (52699195372584506086901706607102417768421413518644619781491938493416292826642834297133610184786644840469028514222299519785670015111276733004451277324131851943) (((315 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F01AtanShifted_exact : atanS q11EdgeS002G028082F01AtanReduced = q11EdgeS002G028082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G028082F01AtanReduced q11EdgeS002G028082F01AtanRatio q11EdgeS002G028082F01AtanIndex q11EdgeS002G028082F01AtanSeries q11EdgeS002G028082F01AtanShifted
    q11EdgeS002G028082F01AtanIndex_exact q11EdgeS002G028082F01AtanRatio_exact q11EdgeS002G028082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F01AtanSeries.lo = N3.frac (52699195371601153820859042648648357298964676982846546077429716577520330406614289153120740764381184988970509942191663638239165412099043538218785348797501186393) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_430632d725efa981
  have hBridge5 : q11EdgeS002G028082F01AtanSeries.hi = N3.frac (52699195372584506086901706607102417768421413518644619781491938493416292826642834297133610184786644840469028514222299519785670015111276733004451277324131851943) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a78c678fbbe3813
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt8 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt9 : ((0 : Int) * ((315 * 2 ^ 520 : Nat) : Int) + (52699195371601153820859042648648357298964676982846546077429716577520330406614289153120740764381184988970509942191663638239165412099043538218785348797501186393 : Int) * 1) * (((315 * 2 ^ 520 : Nat) : Int) : Int) = (52699195371601153820859042648648357298964676982846546077429716577520330406614289153120740764381184988970509942191663638239165412099043538218785348797501186393 : Int) * 1 * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G028082F01AtanSeries.lo) = N3.frac (52699195371601153820859042648648357298964676982846546077429716577520330406614289153120740764381184988970509942191663638239165412099043538218785348797501186393) (((315 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt13 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : ((0 : Int) * ((315 * 2 ^ 520 : Nat) : Int) + (52699195372584506086901706607102417768421413518644619781491938493416292826642834297133610184786644840469028514222299519785670015111276733004451277324131851943 : Int) * 1) * (((315 * 2 ^ 520 : Nat) : Int) : Int) = (52699195372584506086901706607102417768421413518644619781491938493416292826642834297133610184786644840469028514222299519785670015111276733004451277324131851943 : Int) * 1 * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G028082F01AtanSeries.hi) = N3.frac (52699195372584506086901706607102417768421413518644619781491938493416292826642834297133610184786644840469028514222299519785670015111276733004451277324131851943) (((315 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G028082F01AtanShifted.lo = N3.frac (52699195371601153820859042648648357298964676982846546077429716577520330406614289153120740764381184988970509942191663638239165412099043538218785348797501186393) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cda50bd219d969b2
  have hBridge17 : q11EdgeS002G028082F01AtanShifted.hi = N3.frac (52699195372584506086901706607102417768421413518644619781491938493416292826642834297133610184786644840469028514222299519785670015111276733004451277324131851943) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdd535433117b0b5
  have hInt18 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt19 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt20 : (52699195371601153820859042648648357298964676982846546077429716577520330406614289153120740764381184988970509942191663638239165412099043538218785348797501186393 : Int) * ((315 * 2 ^ 520 : Nat) : Int) = (52699195371601153820859042648648357298964676982846546077429716577520330406614289153120740764381184988970509942191663638239165412099043538218785348797501186393 : Int) * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G028082F01AtanSeries.lo) = q11EdgeS002G028082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt24 : (52699195372584506086901706607102417768421413518644619781491938493416292826642834297133610184786644840469028514222299519785670015111276733004451277324131851943 : Int) * ((315 * 2 ^ 520 : Nat) : Int) = (52699195372584506086901706607102417768421413518644619781491938493416292826642834297133610184786644840469028514222299519785670015111276733004451277324131851943 : Int) * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G028082F01AtanSeries.hi) = q11EdgeS002G028082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G028082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2ed61ddd4e545c80 : q11EdgeS002G028082F01AtanPositive.lo = N3.frac (31388371258761313367457678131224923671755504913576653966688148819339476388845090518813648043242912103417918774456939061293389151798345371581972017542316274292704366394596149) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7785ca5f73944dab : q11EdgeS002G028082F01AtanPositive.hi = N3.frac (31388371258780069323562885424083179356035995472488448073413114910776984312542117441385240081918813783268402369142522773748969394875299724351631050250987987598223509447255243) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F01AtanPositive_exact : atanP q11EdgeS002G028082F01AtanMagnitude = q11EdgeS002G028082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G028082F01AtanMagnitude q11EdgeS002G028082F01AtanReduced q11EdgeS002G028082F01AtanShifted q11EdgeS002G028082F01AtanPositive
    q11EdgeS002G028082F01AtanReduced_exact q11EdgeS002G028082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F01AtanMagnitude = N3.frac (305921180725102066981) (14922766393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt7 : (1 : Int) * 14922766393750000000 < (305921180725102066981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290998414331352066980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G028082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G028082F01AtanShifted.lo = N3.frac (52699195371601153820859042648648357298964676982846546077429716577520330406614289153120740764381184988970509942191663638239165412099043538218785348797501186393) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cda50bd219d969b2
  have hBridge24 : q11EdgeS002G028082F01AtanShifted.hi = N3.frac (52699195372584506086901706607102417768421413518644619781491938493416292826642834297133610184786644840469028514222299519785670015111276733004451277324131851943) (((315 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdd535433117b0b5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt33 : ((157079632679489661923 : Int) * ((315 * 2 ^ 520 : Nat) : Int) - (52699195372584506086901706607102417768421413518644619781491938493416292826642834297133610184786644840469028514222299519785670015111276733004451277324131851943 : Int) * 100000000000000000000) * (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) = (31388371258761313367457678131224923671755504913576653966688148819339476388845090518813648043242912103417918774456939061293389151798345371581972017542316274292704366394596149 : Int) * 100000000000000000000 * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082F01AtanShifted.hi) = N3.frac (31388371258761313367457678131224923671755504913576653966688148819339476388845090518813648043242912103417918774456939061293389151798345371581972017542316274292704366394596149) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((315 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt42 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt43 : ((314159265358979323847 : Int) * ((315 * 2 ^ 520 : Nat) : Int) - (52699195371601153820859042648648357298964676982846546077429716577520330406614289153120740764381184988970509942191663638239165412099043538218785348797501186393 : Int) * 200000000000000000000) * (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) = (31388371258780069323562885424083179356035995472488448073413114910776984312542117441385240081918813783268402369142522773748969394875299724351631050250987987598223509447255243 : Int) * 200000000000000000000 * ((315 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082F01AtanShifted.lo) = N3.frac (31388371258780069323562885424083179356035995472488448073413114910776984312542117441385240081918813783268402369142522773748969394875299724351631050250987987598223509447255243) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G028082F01AtanPositive.lo = N3.frac (31388371258761313367457678131224923671755504913576653966688148819339476388845090518813648043242912103417918774456939061293389151798345371581972017542316274292704366394596149) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ed61ddd4e545c80
  have hBridge46 : q11EdgeS002G028082F01AtanPositive.hi = N3.frac (31388371258780069323562885424083179356035995472488448073413114910776984312542117441385240081918813783268402369142522773748969394875299724351631050250987987598223509447255243) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7785ca5f73944dab
  have hInt47 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt48 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt49 : (31388371258761313367457678131224923671755504913576653966688148819339476388845090518813648043242912103417918774456939061293389151798345371581972017542316274292704366394596149 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) = (31388371258761313367457678131224923671755504913576653966688148819339476388845090518813648043242912103417918774456939061293389151798345371581972017542316274292704366394596149 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082F01AtanShifted.hi) = q11EdgeS002G028082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt52 : (((6008148193359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt53 : (31388371258780069323562885424083179356035995472488448073413114910776984312542117441385240081918813783268402369142522773748969394875299724351631050250987987598223509447255243 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) = (31388371258780069323562885424083179356035995472488448073413114910776984312542117441385240081918813783268402369142522773748969394875299724351631050250987987598223509447255243 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082F01AtanShifted.lo) = q11EdgeS002G028082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G028082F01AtanValue_exact : atanI q11EdgeS002G028082F01AtanArgument = q11EdgeS002G028082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G028082F01AtanArgument q11EdgeS002G028082F01AtanMagnitude q11EdgeS002G028082F01AtanPositive q11EdgeS002G028082F01AtanValue
    q11EdgeS002G028082F01AtanMagnitude_exact q11EdgeS002G028082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F01AtanArgument = N3.frac (305921180725102066981) (14922766393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt7 : (0 : Int) * 14922766393750000000 ≤ (305921180725102066981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305921180725102066981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G028082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082F01AtanPositive.lo = N3.frac (31388371258761313367457678131224923671755504913576653966688148819339476388845090518813648043242912103417918774456939061293389151798345371581972017542316274292704366394596149) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ed61ddd4e545c80
  have hBridge10 : q11EdgeS002G028082F01AtanPositive.hi = N3.frac (31388371258780069323562885424083179356035995472488448073413114910776984312542117441385240081918813783268402369142522773748969394875299724351631050250987987598223509447255243) (((6008148193359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7785ca5f73944dab
  have hInt11 : 0 < ((6008148193359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt12 : (1673517375672 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) ≤ (31388371258761313367457678131224923671755504913576653966688148819339476388845090518813648043242912103417918774456939061293389151798345371581972017542316274292704366394596149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1003910447907536049345425774058714476758021195520822176294252232798752037503660027854213399122101170572692080692582506954852688136792418341450436204847375665124117131034624 rfl
  have hInt13 : (31388371258761313367457678131224923671755504913576653966688148819339476388845090518813648043242912103417918774456939061293389151798345371581972017542316274292704366394596149 : Int) * 1099511627776 < ((1673517375672 : Int)+1) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19618450381838157731737669315955160182206823694550485997450483386206890879845789667910388182531095019477894029311045940403216028102285557894519287608221424334875882868965375 rfl
  have hBridge14 : (rdn q11EdgeS002G028082F01AtanPositive.lo) = N3.frac (1673517375672) 1099511627776 := root129_rdn_cert (1673517375672 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((6008148193359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6008148193359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6008148193359374)
  have hInt16 : ((1673517375674 : Int)-1) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) < (31388371258780069323562885424083179356035995472488448073413114910776984312542117441385240081918813783268402369142522773748969394875299724351631050250987987598223509447255243 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1003941445893517948749377747291749606699937795180849537408309578809184608541288672432615534406942474052076573437113219724619218114051480118742599749929158222926246280429567 rfl
  have hInt17 : (31388371258780069323562885424083179356035995472488448073413114910776984312542117441385240081918813783268402369142522773748969394875299724351631050250987987598223509447255243 : Int) * 1099511627776 ≤ (1673517375674 : Int) * ((6008148193359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19618419383852175832333717342722125052264907094890458636336426040196458308808161023331986047246253715998509536566515227633449498125026496117227124063139641777073753719570432 rfl
  have hBridge18 : (rup q11EdgeS002G028082F01AtanPositive.hi) = N3.frac (1673517375674) 1099511627776 := root129_rup_cert (1673517375674 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G028082F01AtanValue.lo = N3.frac (209189671959) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G028082F01AtanValue.hi = N3.frac (836758687837) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1673517375672 : Int) * 137438953472 = (209189671959 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G028082F01AtanPositive.lo) = q11EdgeS002G028082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1673517375674 : Int) * 549755813888 = (836758687837 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G028082F01AtanPositive.hi) = q11EdgeS002G028082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G028082F01 : EV := ⟨⟨((463399194565 : Rat) / 274877906944), ((1853596778265 : Rat) / 1099511627776)⟩, ⟨((1494535788843 : Rat) / 1099511627776), ((373633947211 : Rat) / 274877906944)⟩, ⟨((209189671959 : Rat) / 137438953472), ((836758687837 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G028082F01AtU_exact : edge q11EdgeS002G028082F01U q11EdgeS002G028082Y = q11EdgeS002G028082F01 := by
  refine q11Edge082_exact q11EdgeS002G028082F01U q11EdgeS002G028082Y q11EdgeS002G028082F01LogArgument q11EdgeS002G028082F01AtanArgument q11EdgeS002G028082F01LogValue q11EdgeS002G028082F01AtanValue q11EdgeS002G028082F01
    q11EdgeS002G028082F01LogArgument_exact q11EdgeS002G028082F01AtanArgument_exact q11EdgeS002G028082F01LogValue_exact q11EdgeS002G028082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F01U = N3.frac (305921180725102066981) (78668547729368845000) := rfl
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
  have hInt18 : (0 : Int) * 78668547729368845000 ≤ (305921180725102066981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305921180725102066981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G028082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15733709545873769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15733709545873768 rfl
  have hInt22 : (0 : Int) * 15733709545873769 ≤ (2984553278750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2984553278750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G028082F01LogValue.lo = N3.frac (1494535788843) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G028082F01LogValue.hi = N3.frac (373633947211) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1494535788843 : Int) * (1099511627776 : Int) = (1494535788843 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F01LogValue.lo) = N3.frac (1494535788843) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (373633947211 : Int) * (274877906944 : Int) = (373633947211 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F01LogValue.hi) = N3.frac (373633947211) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G028082F01AtanValue.lo = N3.frac (209189671959) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G028082F01AtanValue.hi = N3.frac (836758687837) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1494535788843 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (395024161067 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F01LogValue.lo) - (1 : Rat)) = N3.frac (395024161067) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86496982968692287487051038720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (305921180725102066981 : Int) * (395024161067 : Int) * (86496982968692287487051038720000 : Int) = (120846257768559534757117166428727 : Int) * 78668547729368845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F01LogValue.lo) - (1 : Rat))) = N3.frac (120846257768559534757117166428727) (86496982968692287487051038720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (135151535888581699198517248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2984553278750000 : Int) * (209189671959 : Int) * (135151535888581699198517248 : Int) = (39021107582866899098203125 : Int) * 15733709545873769 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G028082Y * q11EdgeS002G028082F01AtanValue.lo) = N3.frac (39021107582866899098203125) (135151535888581699198517248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86496982968692287487051038720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (135151535888581699198517248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86496982968692287487051038720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((120846257768559534757117166428727 : Int) * 135151535888581699198517248 + (39021107582866899098203125 : Int) * 86496982968692287487051038720000) * (86496982968692287487051038720000 : Int) = (145819766621594350179967166428727 : Int) * 86496982968692287487051038720000 * 135151535888581699198517248 := rfl
  have hBridge57 : ((q11EdgeS002G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F01AtanValue.lo)) = N3.frac (145819766621594350179967166428727) (86496982968692287487051038720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((373633947211 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (98756040267 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F01LogValue.hi) - (1 : Rat)) = N3.frac (98756040267) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21624245742173071871762759680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (305921180725102066981 : Int) * (98756040267 : Int) * (21624245742173071871762759680000 : Int) = (30211564442216363984460567123927 : Int) * 78668547729368845000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F01LogValue.hi) - (1 : Rat))) = N3.frac (30211564442216363984460567123927) (21624245742173071871762759680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (540606143554326796794068992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2984553278750000 : Int) * (836758687837 : Int) * (540606143554326796794068992 : Int) = (156084430331654130972734375 : Int) * 15733709545873769 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G028082Y * q11EdgeS002G028082F01AtanValue.hi) = N3.frac (156084430331654130972734375) (540606143554326796794068992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21624245742173071871762759680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (540606143554326796794068992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21624245742173071871762759680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((30211564442216363984460567123927 : Int) * 540606143554326796794068992 + (156084430331654130972734375 : Int) * 21624245742173071871762759680000) * (21624245742173071871762759680000 : Int) = (36454941655482529223369942123927 : Int) * 21624245742173071871762759680000 * 540606143554326796794068992 := rfl
  have hBridge77 : ((q11EdgeS002G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F01AtanValue.hi)) = N3.frac (36454941655482529223369942123927) (21624245742173071871762759680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86496982968692287487051038720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1853596778260 : Int) * 86496982968692287487051038720000 ≤ (145819766621594350179967166428727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47521667433140866705410230321152 rfl
  have hInt80 : (145819766621594350179967166428727 : Int) * 1099511627776 < ((1853596778260 : Int)+1) * 86496982968692287487051038720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38975315535551420781640808398847 rfl
  have hBridge81 : (rdn ((q11EdgeS002G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F01AtanValue.lo))) = N3.frac (1853596778260) 1099511627776 := root129_rdn_cert (1853596778260 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21624245742173071871762759680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1853596778265 : Int)-1) * 21624245742173071871762759680000 < (36454941655482529223369942123927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17678285321402667528206891876351 rfl
  have hInt84 : (36454941655482529223369942123927 : Int) * 1099511627776 ≤ (1853596778265 : Int) * 21624245742173071871762759680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3945960420770404343555867803648 rfl
  have hBridge85 : (rup ((q11EdgeS002G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F01AtanValue.hi))) = N3.frac (1853596778265) 1099511627776 := root129_rup_cert (1853596778265 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G028082F01.g.lo = N3.frac (463399194565) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1853596778260 : Int) * 274877906944 = (463399194565 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F01AtanValue.lo))) = q11EdgeS002G028082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G028082F01.g.hi = N3.frac (1853596778265) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1853596778265 : Int) * 1099511627776 = (1853596778265 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F01AtanValue.hi))) = q11EdgeS002G028082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G028082F01.l.lo = N3.frac (1494535788843) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1494535788843 : Int) * 1099511627776 = (1494535788843 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F01LogValue.lo) = q11EdgeS002G028082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G028082F01.l.hi = N3.frac (373633947211) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (373633947211 : Int) * 274877906944 = (373633947211 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F01LogValue.hi) = q11EdgeS002G028082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G028082F01.a.lo = N3.frac (209189671959) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (209189671959 : Int) * 137438953472 = (209189671959 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G028082F01AtanValue.lo = q11EdgeS002G028082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G028082F01.a.hi = N3.frac (836758687837) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (836758687837 : Int) * 549755813888 = (836758687837 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G028082F01AtanValue.hi = q11EdgeS002G028082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G028082F01_exact : edge (q11EdgeS002G028082X + frequencyEdge 1) q11EdgeS002G028082Y = q11EdgeS002G028082F01 := by
  rw [q11EdgeS002G028082F01U_exact]
  exact q11EdgeS002G028082F01AtU_exact

end Li2Lean.P0.Q11Data
end
