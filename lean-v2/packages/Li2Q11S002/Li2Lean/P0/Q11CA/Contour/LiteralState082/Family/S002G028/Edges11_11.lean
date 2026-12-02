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
def q11EdgeS002G028082F02U : Rat := ((384589728454470911981 : Rat) / 78668547729368845000)
def q11EdgeS002G028082F02LogArgument : Rat := ((148131948189526107431952334672841849344361 : Rat) / 6188740401847984058415342056634025000000)
def q11EdgeS002G028082F02AtanArgument : Rat := ((384589728454470911981 : Rat) / 14922766393750000000)
theorem q11EdgeS002G028082F02U_exact : q11EdgeS002G028082X + frequencyEdge 2 = q11EdgeS002G028082F02U := by
  have hBridge1 : q11EdgeS002G028082X = N3.frac (187918359131048799481) (78668547729368845000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187918359131048799481 : Int) * 2 + (5 : Int) * 78668547729368845000) * (78668547729368845000 : Int) = (384589728454470911981 : Int) * 78668547729368845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G028082X + frequencyEdge 2) = N3.frac (384589728454470911981) (78668547729368845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G028082F02U = N3.frac (384589728454470911981) (78668547729368845000) := rfl
  have hInt9 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (384589728454470911981 : Int) * 78668547729368845000 = (384589728454470911981 : Int) * 78668547729368845000 := rfl
  have hBridge12 : (q11EdgeS002G028082X + frequencyEdge 2) = q11EdgeS002G028082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G028082F02LogArgument_exact : q11EdgeS002G028082F02U ^ 2 + q11EdgeS002G028082Y ^ 2 = q11EdgeS002G028082F02LogArgument := by
  have hBridge1 : q11EdgeS002G028082F02U = N3.frac (384589728454470911981) (78668547729368845000) := rfl
  have hInt2 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (384589728454470911981 : Int) * (384589728454470911981 : Int) * (6188740401847984058415342056634025000000 : Int) = (147909259232683673051913272172841849344361 : Int) * 78668547729368845000 * 78668547729368845000 := rfl
  have hBridge6 : (q11EdgeS002G028082F02U * q11EdgeS002G028082F02U) = N3.frac (147909259232683673051913272172841849344361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F02U ^ 2) = (q11EdgeS002G028082F02U * q11EdgeS002G028082F02U) := pow_two q11EdgeS002G028082F02U
  have hBridge8 : (q11EdgeS002G028082F02U ^ 2) = N3.frac (147909259232683673051913272172841849344361) (6188740401847984058415342056634025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((147909259232683673051913272172841849344361 : Int) * 247549616073919362336613682265361 + (8907558273697375201562500000000 : Int) * 6188740401847984058415342056634025000000) * (6188740401847984058415342056634025000000 : Int) = (148131948189526107431952334672841849344361 : Int) * 6188740401847984058415342056634025000000 * 247549616073919362336613682265361 := rfl
  have hBridge21 : ((q11EdgeS002G028082F02U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = N3.frac (148131948189526107431952334672841849344361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G028082F02LogArgument = N3.frac (148131948189526107431952334672841849344361) (6188740401847984058415342056634025000000) := rfl
  have hInt23 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148131948189526107431952334672841849344361 : Int) * 6188740401847984058415342056634025000000 = (148131948189526107431952334672841849344361 : Int) * 6188740401847984058415342056634025000000 := rfl
  have hBridge26 : ((q11EdgeS002G028082F02U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = q11EdgeS002G028082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G028082F02AtanArgument_exact : q11EdgeS002G028082F02U / q11EdgeS002G028082Y = q11EdgeS002G028082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G028082F02U = N3.frac (384589728454470911981) (78668547729368845000) := rfl
  have hBridge2 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2984553278750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (384589728454470911981 : Int) * 15733709545873769 * (14922766393750000000 : Int) = (384589728454470911981 : Int) * 78668547729368845000 * (2984553278750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G028082F02U / q11EdgeS002G028082Y) = N3.frac (384589728454470911981) (14922766393750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G028082F02AtanArgument = N3.frac (384589728454470911981) (14922766393750000000) := rfl
  have hInt10 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (384589728454470911981 : Int) * 14922766393750000000 = (384589728454470911981 : Int) * 14922766393750000000 := rfl
  have hBridge13 : (q11EdgeS002G028082F02U / q11EdgeS002G028082Y) = q11EdgeS002G028082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G028082F02LogK : Int := 5
def q11EdgeS002G028082F02LogDown : Rat := ((411212512825 : Rat) / 549755813888)
def q11EdgeS002G028082F02LogUp : Rat := ((822425025651 : Rat) / 1099511627776)
def q11EdgeS002G028082F02LogY : Rat := ((-138543301063 : Rat) / 960968326713)
theorem q11EdgeS002G028082F02LogK_exact : logRed q11EdgeS002G028082F02LogArgument = q11EdgeS002G028082F02LogK := by
  have hBridge1 : q11EdgeS002G028082F02LogArgument = N3.frac (148131948189526107431952334672841849344361) (6188740401847984058415342056634025000000) := rfl
  have hInt2 : (6188740401847984058415342056634025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (543918622061975428315950971988226169241 : Int) * 148131948189526107431952334672841849344361 + (-13019083029972289390125187927954257926099 : Int) * 6188740401847984058415342056634025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G028082F02LogArgument.num = (148131948189526107431952334672841849344361 : Int) ∧ q11EdgeS002G028082F02LogArgument.den = (6188740401847984058415342056634025000000 : Nat) := N3.canonical hInt2 (543918622061975428315950971988226169241) (-13019083029972289390125187927954257926099) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 148131948189526107431952334672841849344361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (148131948189526107431952334672841849344361 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 148131948189526107431952334672841849344361 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (148131948189526107431952334672841849344361 : Int) * 1 * (99019846429567744934645472906144400000000 : Int) = (148131948189526107431952334672841849344361 : Int) * 6188740401847984058415342056634025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G028082F02LogArgument / pow2z (4 : Int)) = N3.frac (148131948189526107431952334672841849344361) (99019846429567744934645472906144400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (99019846429567744934645472906144400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99019846429567744934645472906144399999999 rfl
  have hInt41 : (4 : Int) * 99019846429567744934645472906144400000000 < (148131948189526107431952334672841849344361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48316458850307342557275112393947948033082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G028082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G028082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G028082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 148131948189526107431952334672841849344361 : Int) - (Nat.log2 6188740401847984058415342056634025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G028082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G028082F02LogDown_exact : rdn (q11EdgeS002G028082F02LogArgument / pow2z q11EdgeS002G028082F02LogK) = q11EdgeS002G028082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G028082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G028082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F02LogArgument = N3.frac (148131948189526107431952334672841849344361) (6188740401847984058415342056634025000000) := rfl
  have hInt10 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (198039692859135489869290945812288800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148131948189526107431952334672841849344361 : Int) * 1 * (198039692859135489869290945812288800000000 : Int) = (148131948189526107431952334672841849344361 : Int) * 6188740401847984058415342056634025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F02LogArgument / pow2z q11EdgeS002G028082F02LogK) = N3.frac (148131948189526107431952334672841849344361) (198039692859135489869290945812288800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (198039692859135489869290945812288800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (822425025650 : Int) * 198039692859135489869290945812288800000000 ≤ (148131948189526107431952334672841849344361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103319443978041392795489767224801476571136 rfl
  have hInt18 : (148131948189526107431952334672841849344361 : Int) * 1099511627776 < ((822425025650 : Int)+1) * 198039692859135489869290945812288800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94720248881094097073801178587487323428863 rfl
  have hBridge19 : (rdn (q11EdgeS002G028082F02LogArgument / pow2z q11EdgeS002G028082F02LogK)) = N3.frac (822425025650) 1099511627776 := root129_rdn_cert (822425025650 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082F02LogDown = N3.frac (411212512825) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822425025650 : Int) * 549755813888 = (411212512825 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G028082F02LogArgument / pow2z q11EdgeS002G028082F02LogK)) = q11EdgeS002G028082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082F02LogUp_exact : rup (q11EdgeS002G028082F02LogArgument / pow2z q11EdgeS002G028082F02LogK) = q11EdgeS002G028082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G028082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G028082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F02LogArgument = N3.frac (148131948189526107431952334672841849344361) (6188740401847984058415342056634025000000) := rfl
  have hInt10 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (198039692859135489869290945812288800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148131948189526107431952334672841849344361 : Int) * 1 * (198039692859135489869290945812288800000000 : Int) = (148131948189526107431952334672841849344361 : Int) * 6188740401847984058415342056634025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F02LogArgument / pow2z q11EdgeS002G028082F02LogK) = N3.frac (148131948189526107431952334672841849344361) (198039692859135489869290945812288800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (198039692859135489869290945812288800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((822425025651 : Int)-1) * 198039692859135489869290945812288800000000 < (148131948189526107431952334672841849344361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103319443978041392795489767224801476571135 rfl
  have hInt18 : (148131948189526107431952334672841849344361 : Int) * 1099511627776 ≤ (822425025651 : Int) * 198039692859135489869290945812288800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94720248881094097073801178587487323428864 rfl
  have hBridge19 : (rup (q11EdgeS002G028082F02LogArgument / pow2z q11EdgeS002G028082F02LogK)) = N3.frac (822425025651) 1099511627776 := root129_rup_cert (822425025651 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082F02LogUp = N3.frac (822425025651) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822425025651 : Int) * 1099511627776 = (822425025651 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G028082F02LogArgument / pow2z q11EdgeS002G028082F02LogK)) = q11EdgeS002G028082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082F02LogY_exact : logCoordinate q11EdgeS002G028082F02LogDown = q11EdgeS002G028082F02LogY := by
  have hBridge1 : q11EdgeS002G028082F02LogDown = N3.frac (411212512825) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((411212512825 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-138543301063 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G028082F02LogDown - (1 : Rat)) = N3.frac (-138543301063) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((411212512825 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (960968326713 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G028082F02LogDown + (1 : Rat)) = N3.frac (960968326713) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-138543301063 : Int) * 549755813888 * (960968326713 : Int) = (-138543301063 : Int) * 549755813888 * (960968326713 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G028082F02LogDown - (1 : Rat)) / (q11EdgeS002G028082F02LogDown + (1 : Rat))) = N3.frac (-138543301063) (960968326713) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G028082F02LogDown = ((q11EdgeS002G028082F02LogDown - (1 : Rat)) / (q11EdgeS002G028082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G028082F02LogDown = N3.frac (-138543301063) (960968326713) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G028082F02LogY = N3.frac (-138543301063) (960968326713) := rfl
  have hInt23 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-138543301063 : Int) * 960968326713 = (-138543301063 : Int) * 960968326713 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G028082F02LogDown = q11EdgeS002G028082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G028082F02LogH0 : Rat := ((86789386840335836293384534436060663592392887407411229064128815365588499177642823875973421347822736599283696647273739468996 : Rat) / 86184707377428257270104024144270264862782402717286825289023940479488404528261812215181834585183225286108736131801887048955)
def q11EdgeS002G028082F02LogH1 : Rat := ((31503162688421602868741877761604083373842438226021348808796434133920341982098677119271909930011289 : Rat) / 93328022563515536813585741975752059823405898703254501481862338293399529717752475057640791958713195)
def q11EdgeS002G028082F02LogH2 : Rat := ((20517702460845642786633798982750773847460620993425197501562443309121252896 : Rat) / 101063402785274667867435522369720362620084661564250082656310366684495144155)
def q11EdgeS002G028082F02LogH3 : Rat := ((3178263939193676780119492776611328164986407198877 : Rat) / 21887984127355807173094878330617437762650659222799)
def q11EdgeS002G028082F02LogH4 : Rat := ((382622577438011545022140 : Rat) / 3386020458133804734409353)
def q11EdgeS002G028082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082F02LogP1 : Rat := ((19194246269433056929969 : Rat) / 923460124945583109384369)
def q11EdgeS002G028082F02LogP2 : Rat := ((368419089851644823085831683375916175370340961 : Rat) / 852778602364511967782917337556523549194181528161)
def q11EdgeS002G028082F02LogP3 : Rat := ((7071526740972855849021516326150710779342762196590692577187429160209 : Rat) / 787507034690451957408588485997821007429231129072078566153067792346715409)
def q11EdgeS002G028082F02LogP4 : Rat := ((135732625767114341470995459882280510340925934085374557500221802837999666147040777394403521 : Rat) / 727231344650770416729239547863003063559007002882502608949576662026489841956512792656941236041921)
def q11EdgeS002G028082F02LogP5 : Rat := ((2605285445770787665887384297839022298137691228274264470317984265610236620339665593768073742427388672886224020849 : Rat) / 671569148395544861844966421903404661268434306887949287966420315424584970350092043235183126637791365865782359468586132849)
def q11EdgeS002G028082F02LogP6 : Rat := ((50006490448294179901988559574418000460747049223977371707482344475237469449435411971034472885937071551461672274260729827282650988923681 : Rat) / 620167329686948702673387594958740392743641318232487445287636240771944538694337043175120724434623925445312324863237314035544176336225430838037281)
theorem q11EdgeS002G028082F02LogH6_exact : hsum (q11EdgeS002G028082F02LogY ^ 2) 6 0 = q11EdgeS002G028082F02LogH6 := by
  have hBridge1 : q11EdgeS002G028082F02LogY = N3.frac (-138543301063) (960968326713) := rfl
  have hInt2 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138543301063 : Int) * (-138543301063 : Int) * (923460124945583109384369 : Int) = (19194246269433056929969 : Int) * 960968326713 * 960968326713 := rfl
  have hBridge6 : (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) = N3.frac (19194246269433056929969) (923460124945583109384369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F02LogY ^ 2) = (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) := pow_two q11EdgeS002G028082F02LogY
  have hBridge8 : (q11EdgeS002G028082F02LogY ^ 2) = N3.frac (19194246269433056929969) (923460124945583109384369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G028082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G028082F02LogH5_exact : hsum (q11EdgeS002G028082F02LogY ^ 2) 5 1 = q11EdgeS002G028082F02LogH5 := by
  have hBridge1 : q11EdgeS002G028082F02LogY = N3.frac (-138543301063) (960968326713) := rfl
  have hInt2 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138543301063 : Int) * (-138543301063 : Int) * (923460124945583109384369 : Int) = (19194246269433056929969 : Int) * 960968326713 * 960968326713 := rfl
  have hBridge6 : (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) = N3.frac (19194246269433056929969) (923460124945583109384369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F02LogY ^ 2) = (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) := pow_two q11EdgeS002G028082F02LogY
  have hBridge8 : (q11EdgeS002G028082F02LogY ^ 2) = N3.frac (19194246269433056929969) (923460124945583109384369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19194246269433056929969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 923460124945583109384369 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G028082F02LogY ^ 2) * q11EdgeS002G028082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082F02LogY ^ 2) * q11EdgeS002G028082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082F02LogY ^ 2) * q11EdgeS002G028082F02LogH6)) = q11EdgeS002G028082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F02LogY ^ 2) 5 0 q11EdgeS002G028082F02LogH6 q11EdgeS002G028082F02LogH5 q11EdgeS002G028082F02LogH6_exact hBridge32
theorem q11EdgeS002G028082F02LogH4_exact : hsum (q11EdgeS002G028082F02LogY ^ 2) 4 2 = q11EdgeS002G028082F02LogH4 := by
  have hBridge1 : q11EdgeS002G028082F02LogY = N3.frac (-138543301063) (960968326713) := rfl
  have hInt2 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138543301063 : Int) * (-138543301063 : Int) * (923460124945583109384369 : Int) = (19194246269433056929969 : Int) * 960968326713 * 960968326713 := rfl
  have hBridge6 : (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) = N3.frac (19194246269433056929969) (923460124945583109384369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F02LogY ^ 2) = (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) := pow_two q11EdgeS002G028082F02LogY
  have hBridge8 : (q11EdgeS002G028082F02LogY ^ 2) = N3.frac (19194246269433056929969) (923460124945583109384369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F02LogH4 = N3.frac (382622577438011545022140) (3386020458133804734409353) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10158061374401414203228059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19194246269433056929969 : Int) * (1 : Int) * (10158061374401414203228059 : Int) = (19194246269433056929969 : Int) * 923460124945583109384369 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G028082F02LogY ^ 2) * q11EdgeS002G028082F02LogH5) = N3.frac (19194246269433056929969) (10158061374401414203228059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10158061374401414203228059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3386020458133804734409353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10158061374401414203228059 + (19194246269433056929969 : Int) * 9) * (3386020458133804734409353 : Int) = (382622577438011545022140 : Int) * 9 * 10158061374401414203228059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082F02LogY ^ 2) * q11EdgeS002G028082F02LogH5)) = N3.frac (382622577438011545022140) (3386020458133804734409353) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3386020458133804734409353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3386020458133804734409353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (382622577438011545022140 : Int) * 3386020458133804734409353 = (382622577438011545022140 : Int) * 3386020458133804734409353 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082F02LogY ^ 2) * q11EdgeS002G028082F02LogH5)) = q11EdgeS002G028082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F02LogY ^ 2) 4 1 q11EdgeS002G028082F02LogH5 q11EdgeS002G028082F02LogH4 q11EdgeS002G028082F02LogH5_exact hBridge32
theorem q11EdgeS002G028082F02LogH3_exact : hsum (q11EdgeS002G028082F02LogY ^ 2) 3 3 = q11EdgeS002G028082F02LogH3 := by
  have hBridge1 : q11EdgeS002G028082F02LogY = N3.frac (-138543301063) (960968326713) := rfl
  have hInt2 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138543301063 : Int) * (-138543301063 : Int) * (923460124945583109384369 : Int) = (19194246269433056929969 : Int) * 960968326713 * 960968326713 := rfl
  have hBridge6 : (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) = N3.frac (19194246269433056929969) (923460124945583109384369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F02LogY ^ 2) = (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) := pow_two q11EdgeS002G028082F02LogY
  have hBridge8 : (q11EdgeS002G028082F02LogY ^ 2) = N3.frac (19194246269433056929969) (923460124945583109384369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F02LogH3 = N3.frac (3178263939193676780119492776611328164986407198877) (21887984127355807173094878330617437762650659222799) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F02LogH4 = N3.frac (382622577438011545022140) (3386020458133804734409353) := rfl
  have hInt19 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3386020458133804734409353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3126854875336543881870696904373919680378665603257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19194246269433056929969 : Int) * (382622577438011545022140 : Int) * (3126854875336543881870696904373919680378665603257 : Int) = (7344151979590414035542267462486926372534513660 : Int) * 923460124945583109384369 * 3386020458133804734409353 := rfl
  have hBridge23 : ((q11EdgeS002G028082F02LogY ^ 2) * q11EdgeS002G028082F02LogH4) = N3.frac (7344151979590414035542267462486926372534513660) (3126854875336543881870696904373919680378665603257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3126854875336543881870696904373919680378665603257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21887984127355807173094878330617437762650659222799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3126854875336543881870696904373919680378665603257 + (7344151979590414035542267462486926372534513660 : Int) * 7) * (21887984127355807173094878330617437762650659222799 : Int) = (3178263939193676780119492776611328164986407198877 : Int) * 7 * 3126854875336543881870696904373919680378665603257 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082F02LogY ^ 2) * q11EdgeS002G028082F02LogH4)) = N3.frac (3178263939193676780119492776611328164986407198877) (21887984127355807173094878330617437762650659222799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21887984127355807173094878330617437762650659222799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21887984127355807173094878330617437762650659222799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3178263939193676780119492776611328164986407198877 : Int) * 21887984127355807173094878330617437762650659222799 = (3178263939193676780119492776611328164986407198877 : Int) * 21887984127355807173094878330617437762650659222799 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082F02LogY ^ 2) * q11EdgeS002G028082F02LogH4)) = q11EdgeS002G028082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F02LogY ^ 2) 3 2 q11EdgeS002G028082F02LogH4 q11EdgeS002G028082F02LogH3 q11EdgeS002G028082F02LogH4_exact hBridge32
theorem q11EdgeS002G028082F02LogH2_exact : hsum (q11EdgeS002G028082F02LogY ^ 2) 2 4 = q11EdgeS002G028082F02LogH2 := by
  have hBridge1 : q11EdgeS002G028082F02LogY = N3.frac (-138543301063) (960968326713) := rfl
  have hInt2 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138543301063 : Int) * (-138543301063 : Int) * (923460124945583109384369 : Int) = (19194246269433056929969 : Int) * 960968326713 * 960968326713 := rfl
  have hBridge6 : (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) = N3.frac (19194246269433056929969) (923460124945583109384369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F02LogY ^ 2) = (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) := pow_two q11EdgeS002G028082F02LogY
  have hBridge8 : (q11EdgeS002G028082F02LogY ^ 2) = N3.frac (19194246269433056929969) (923460124945583109384369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F02LogH2 = N3.frac (20517702460845642786633798982750773847460620993425197501562443309121252896) (101063402785274667867435522369720362620084661564250082656310366684495144155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F02LogH3 = N3.frac (3178263939193676780119492776611328164986407198877) (21887984127355807173094878330617437762650659222799) := rfl
  have hInt19 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21887984127355807173094878330617437762650659222799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20212680557054933573487104473944072524016932312850016531262073336899028831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19194246269433056929969 : Int) * (3178263939193676780119492776611328164986407198877 : Int) * (20212680557054933573487104473944072524016932312850016531262073336899028831 : Int) = (61004380758141842629338901761340264688737736115036194060073994444444813 : Int) * 923460124945583109384369 * 21887984127355807173094878330617437762650659222799 := rfl
  have hBridge23 : ((q11EdgeS002G028082F02LogY ^ 2) * q11EdgeS002G028082F02LogH3) = N3.frac (61004380758141842629338901761340264688737736115036194060073994444444813) (20212680557054933573487104473944072524016932312850016531262073336899028831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20212680557054933573487104473944072524016932312850016531262073336899028831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (101063402785274667867435522369720362620084661564250082656310366684495144155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20212680557054933573487104473944072524016932312850016531262073336899028831 + (61004380758141842629338901761340264688737736115036194060073994444444813 : Int) * 5) * (101063402785274667867435522369720362620084661564250082656310366684495144155 : Int) = (20517702460845642786633798982750773847460620993425197501562443309121252896 : Int) * 5 * 20212680557054933573487104473944072524016932312850016531262073336899028831 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082F02LogY ^ 2) * q11EdgeS002G028082F02LogH3)) = N3.frac (20517702460845642786633798982750773847460620993425197501562443309121252896) (101063402785274667867435522369720362620084661564250082656310366684495144155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101063402785274667867435522369720362620084661564250082656310366684495144155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101063402785274667867435522369720362620084661564250082656310366684495144155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20517702460845642786633798982750773847460620993425197501562443309121252896 : Int) * 101063402785274667867435522369720362620084661564250082656310366684495144155 = (20517702460845642786633798982750773847460620993425197501562443309121252896 : Int) * 101063402785274667867435522369720362620084661564250082656310366684495144155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082F02LogY ^ 2) * q11EdgeS002G028082F02LogH3)) = q11EdgeS002G028082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F02LogY ^ 2) 2 3 q11EdgeS002G028082F02LogH3 q11EdgeS002G028082F02LogH2 q11EdgeS002G028082F02LogH3_exact hBridge32
theorem q11EdgeS002G028082F02LogH1_exact : hsum (q11EdgeS002G028082F02LogY ^ 2) 1 5 = q11EdgeS002G028082F02LogH1 := by
  have hBridge1 : q11EdgeS002G028082F02LogY = N3.frac (-138543301063) (960968326713) := rfl
  have hInt2 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138543301063 : Int) * (-138543301063 : Int) * (923460124945583109384369 : Int) = (19194246269433056929969 : Int) * 960968326713 * 960968326713 := rfl
  have hBridge6 : (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) = N3.frac (19194246269433056929969) (923460124945583109384369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F02LogY ^ 2) = (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) := pow_two q11EdgeS002G028082F02LogY
  have hBridge8 : (q11EdgeS002G028082F02LogY ^ 2) = N3.frac (19194246269433056929969) (923460124945583109384369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F02LogH1 = N3.frac (31503162688421602868741877761604083373842438226021348808796434133920341982098677119271909930011289) (93328022563515536813585741975752059823405898703254501481862338293399529717752475057640791958713195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F02LogH2 = N3.frac (20517702460845642786633798982750773847460620993425197501562443309121252896) (101063402785274667867435522369720362620084661564250082656310366684495144155) := rfl
  have hInt19 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101063402785274667867435522369720362620084661564250082656310366684495144155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93328022563515536813585741975752059823405898703254501481862338293399529717752475057640791958713195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19194246269433056929969 : Int) * (20517702460845642786633798982750773847460620993425197501562443309121252896 : Int) * (93328022563515536813585741975752059823405898703254501481862338293399529717752475057640791958713195 : Int) = (393821833916423930879963769686730099373805324936514981508988036120498742847852100058312610440224 : Int) * 923460124945583109384369 * 101063402785274667867435522369720362620084661564250082656310366684495144155 := rfl
  have hBridge23 : ((q11EdgeS002G028082F02LogY ^ 2) * q11EdgeS002G028082F02LogH2) = N3.frac (393821833916423930879963769686730099373805324936514981508988036120498742847852100058312610440224) (93328022563515536813585741975752059823405898703254501481862338293399529717752475057640791958713195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93328022563515536813585741975752059823405898703254501481862338293399529717752475057640791958713195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93328022563515536813585741975752059823405898703254501481862338293399529717752475057640791958713195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 93328022563515536813585741975752059823405898703254501481862338293399529717752475057640791958713195 + (393821833916423930879963769686730099373805324936514981508988036120498742847852100058312610440224 : Int) * 3) * (93328022563515536813585741975752059823405898703254501481862338293399529717752475057640791958713195 : Int) = (31503162688421602868741877761604083373842438226021348808796434133920341982098677119271909930011289 : Int) * 3 * 93328022563515536813585741975752059823405898703254501481862338293399529717752475057640791958713195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082F02LogY ^ 2) * q11EdgeS002G028082F02LogH2)) = N3.frac (31503162688421602868741877761604083373842438226021348808796434133920341982098677119271909930011289) (93328022563515536813585741975752059823405898703254501481862338293399529717752475057640791958713195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93328022563515536813585741975752059823405898703254501481862338293399529717752475057640791958713195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93328022563515536813585741975752059823405898703254501481862338293399529717752475057640791958713195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31503162688421602868741877761604083373842438226021348808796434133920341982098677119271909930011289 : Int) * 93328022563515536813585741975752059823405898703254501481862338293399529717752475057640791958713195 = (31503162688421602868741877761604083373842438226021348808796434133920341982098677119271909930011289 : Int) * 93328022563515536813585741975752059823405898703254501481862338293399529717752475057640791958713195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082F02LogY ^ 2) * q11EdgeS002G028082F02LogH2)) = q11EdgeS002G028082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F02LogY ^ 2) 1 4 q11EdgeS002G028082F02LogH2 q11EdgeS002G028082F02LogH1 q11EdgeS002G028082F02LogH2_exact hBridge32
theorem q11EdgeS002G028082F02LogH0_exact : hsum (q11EdgeS002G028082F02LogY ^ 2) 0 6 = q11EdgeS002G028082F02LogH0 := by
  have hBridge1 : q11EdgeS002G028082F02LogY = N3.frac (-138543301063) (960968326713) := rfl
  have hInt2 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138543301063 : Int) * (-138543301063 : Int) * (923460124945583109384369 : Int) = (19194246269433056929969 : Int) * 960968326713 * 960968326713 := rfl
  have hBridge6 : (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) = N3.frac (19194246269433056929969) (923460124945583109384369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F02LogY ^ 2) = (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) := pow_two q11EdgeS002G028082F02LogY
  have hBridge8 : (q11EdgeS002G028082F02LogY ^ 2) = N3.frac (19194246269433056929969) (923460124945583109384369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F02LogH0 = N3.frac (86789386840335836293384534436060663592392887407411229064128815365588499177642823875973421347822736599283696647273739468996) (86184707377428257270104024144270264862782402717286825289023940479488404528261812215181834585183225286108736131801887048955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F02LogH1 = N3.frac (31503162688421602868741877761604083373842438226021348808796434133920341982098677119271909930011289) (93328022563515536813585741975752059823405898703254501481862338293399529717752475057640791958713195) := rfl
  have hInt19 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93328022563515536813585741975752059823405898703254501481862338293399529717752475057640791958713195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86184707377428257270104024144270264862782402717286825289023940479488404528261812215181834585183225286108736131801887048955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19194246269433056929969 : Int) * (31503162688421602868741877761604083373842438226021348808796434133920341982098677119271909930011289 : Int) * (86184707377428257270104024144270264862782402717286825289023940479488404528261812215181834585183225286108736131801887048955 : Int) = (604679462907579023280510291790398729610484690124403775104874886100094649381011660791586762639511313174960515471852420041 : Int) * 923460124945583109384369 * 93328022563515536813585741975752059823405898703254501481862338293399529717752475057640791958713195 := rfl
  have hBridge23 : ((q11EdgeS002G028082F02LogY ^ 2) * q11EdgeS002G028082F02LogH1) = N3.frac (604679462907579023280510291790398729610484690124403775104874886100094649381011660791586762639511313174960515471852420041) (86184707377428257270104024144270264862782402717286825289023940479488404528261812215181834585183225286108736131801887048955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86184707377428257270104024144270264862782402717286825289023940479488404528261812215181834585183225286108736131801887048955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86184707377428257270104024144270264862782402717286825289023940479488404528261812215181834585183225286108736131801887048955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 86184707377428257270104024144270264862782402717286825289023940479488404528261812215181834585183225286108736131801887048955 + (604679462907579023280510291790398729610484690124403775104874886100094649381011660791586762639511313174960515471852420041 : Int) * 1) * (86184707377428257270104024144270264862782402717286825289023940479488404528261812215181834585183225286108736131801887048955 : Int) = (86789386840335836293384534436060663592392887407411229064128815365588499177642823875973421347822736599283696647273739468996 : Int) * 1 * 86184707377428257270104024144270264862782402717286825289023940479488404528261812215181834585183225286108736131801887048955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082F02LogY ^ 2) * q11EdgeS002G028082F02LogH1)) = N3.frac (86789386840335836293384534436060663592392887407411229064128815365588499177642823875973421347822736599283696647273739468996) (86184707377428257270104024144270264862782402717286825289023940479488404528261812215181834585183225286108736131801887048955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86184707377428257270104024144270264862782402717286825289023940479488404528261812215181834585183225286108736131801887048955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86184707377428257270104024144270264862782402717286825289023940479488404528261812215181834585183225286108736131801887048955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86789386840335836293384534436060663592392887407411229064128815365588499177642823875973421347822736599283696647273739468996 : Int) * 86184707377428257270104024144270264862782402717286825289023940479488404528261812215181834585183225286108736131801887048955 = (86789386840335836293384534436060663592392887407411229064128815365588499177642823875973421347822736599283696647273739468996 : Int) * 86184707377428257270104024144270264862782402717286825289023940479488404528261812215181834585183225286108736131801887048955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082F02LogY ^ 2) * q11EdgeS002G028082F02LogH1)) = q11EdgeS002G028082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F02LogY ^ 2) 0 5 q11EdgeS002G028082F02LogH1 q11EdgeS002G028082F02LogH0 q11EdgeS002G028082F02LogH1_exact hBridge32
theorem q11EdgeS002G028082F02LogP0_exact : (q11EdgeS002G028082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G028082F02LogP0 := by
  have hBridge1 : q11EdgeS002G028082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G028082F02LogP1_exact : (q11EdgeS002G028082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G028082F02LogP1 := by
  have hBridge1 : q11EdgeS002G028082F02LogP1 = N3.frac (19194246269433056929969) (923460124945583109384369) := rfl
  have hBridge2 : q11EdgeS002G028082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082F02LogY = N3.frac (-138543301063) (960968326713) := rfl
  have hInt4 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138543301063 : Int) * (-138543301063 : Int) * (923460124945583109384369 : Int) = (19194246269433056929969 : Int) * 960968326713 * 960968326713 := rfl
  have hBridge8 : (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) = N3.frac (19194246269433056929969) (923460124945583109384369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F02LogY ^ 2) = (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) := pow_two q11EdgeS002G028082F02LogY
  have hBridge10 : (q11EdgeS002G028082F02LogY ^ 2) = N3.frac (19194246269433056929969) (923460124945583109384369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19194246269433056929969 : Int) * (923460124945583109384369 : Int) = (19194246269433056929969 : Int) * 1 * 923460124945583109384369 := rfl
  have hBridge15 : (q11EdgeS002G028082F02LogP0 * (q11EdgeS002G028082F02LogY ^ 2)) = N3.frac (19194246269433056929969) (923460124945583109384369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19194246269433056929969 : Int) * 923460124945583109384369 = (19194246269433056929969 : Int) * 923460124945583109384369 := rfl
  have hBridge19 : (q11EdgeS002G028082F02LogP0 * (q11EdgeS002G028082F02LogY ^ 2)) = q11EdgeS002G028082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F02LogY ^ 2) 0 q11EdgeS002G028082F02LogP0 q11EdgeS002G028082F02LogP1 q11EdgeS002G028082F02LogP0_exact hBridge19
theorem q11EdgeS002G028082F02LogP2_exact : (q11EdgeS002G028082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G028082F02LogP2 := by
  have hBridge1 : q11EdgeS002G028082F02LogP2 = N3.frac (368419089851644823085831683375916175370340961) (852778602364511967782917337556523549194181528161) := rfl
  have hBridge2 : q11EdgeS002G028082F02LogP1 = N3.frac (19194246269433056929969) (923460124945583109384369) := rfl
  have hBridge3 : q11EdgeS002G028082F02LogY = N3.frac (-138543301063) (960968326713) := rfl
  have hInt4 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138543301063 : Int) * (-138543301063 : Int) * (923460124945583109384369 : Int) = (19194246269433056929969 : Int) * 960968326713 * 960968326713 := rfl
  have hBridge8 : (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) = N3.frac (19194246269433056929969) (923460124945583109384369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F02LogY ^ 2) = (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) := pow_two q11EdgeS002G028082F02LogY
  have hBridge10 : (q11EdgeS002G028082F02LogY ^ 2) = N3.frac (19194246269433056929969) (923460124945583109384369) := hBridge9.trans hBridge8
  have hInt11 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (852778602364511967782917337556523549194181528161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19194246269433056929969 : Int) * (19194246269433056929969 : Int) * (852778602364511967782917337556523549194181528161 : Int) = (368419089851644823085831683375916175370340961 : Int) * 923460124945583109384369 * 923460124945583109384369 := rfl
  have hBridge15 : (q11EdgeS002G028082F02LogP1 * (q11EdgeS002G028082F02LogY ^ 2)) = N3.frac (368419089851644823085831683375916175370340961) (852778602364511967782917337556523549194181528161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (852778602364511967782917337556523549194181528161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (852778602364511967782917337556523549194181528161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (368419089851644823085831683375916175370340961 : Int) * 852778602364511967782917337556523549194181528161 = (368419089851644823085831683375916175370340961 : Int) * 852778602364511967782917337556523549194181528161 := rfl
  have hBridge19 : (q11EdgeS002G028082F02LogP1 * (q11EdgeS002G028082F02LogY ^ 2)) = q11EdgeS002G028082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F02LogY ^ 2) 1 q11EdgeS002G028082F02LogP1 q11EdgeS002G028082F02LogP2 q11EdgeS002G028082F02LogP1_exact hBridge19
theorem q11EdgeS002G028082F02LogP3_exact : (q11EdgeS002G028082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G028082F02LogP3 := by
  have hBridge1 : q11EdgeS002G028082F02LogP3 = N3.frac (7071526740972855849021516326150710779342762196590692577187429160209) (787507034690451957408588485997821007429231129072078566153067792346715409) := rfl
  have hBridge2 : q11EdgeS002G028082F02LogP2 = N3.frac (368419089851644823085831683375916175370340961) (852778602364511967782917337556523549194181528161) := rfl
  have hBridge3 : q11EdgeS002G028082F02LogY = N3.frac (-138543301063) (960968326713) := rfl
  have hInt4 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138543301063 : Int) * (-138543301063 : Int) * (923460124945583109384369 : Int) = (19194246269433056929969 : Int) * 960968326713 * 960968326713 := rfl
  have hBridge8 : (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) = N3.frac (19194246269433056929969) (923460124945583109384369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F02LogY ^ 2) = (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) := pow_two q11EdgeS002G028082F02LogY
  have hBridge10 : (q11EdgeS002G028082F02LogY ^ 2) = N3.frac (19194246269433056929969) (923460124945583109384369) := hBridge9.trans hBridge8
  have hInt11 : (852778602364511967782917337556523549194181528161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (787507034690451957408588485997821007429231129072078566153067792346715409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (368419089851644823085831683375916175370340961 : Int) * (19194246269433056929969 : Int) * (787507034690451957408588485997821007429231129072078566153067792346715409 : Int) = (7071526740972855849021516326150710779342762196590692577187429160209 : Int) * 852778602364511967782917337556523549194181528161 * 923460124945583109384369 := rfl
  have hBridge15 : (q11EdgeS002G028082F02LogP2 * (q11EdgeS002G028082F02LogY ^ 2)) = N3.frac (7071526740972855849021516326150710779342762196590692577187429160209) (787507034690451957408588485997821007429231129072078566153067792346715409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (787507034690451957408588485997821007429231129072078566153067792346715409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (787507034690451957408588485997821007429231129072078566153067792346715409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7071526740972855849021516326150710779342762196590692577187429160209 : Int) * 787507034690451957408588485997821007429231129072078566153067792346715409 = (7071526740972855849021516326150710779342762196590692577187429160209 : Int) * 787507034690451957408588485997821007429231129072078566153067792346715409 := rfl
  have hBridge19 : (q11EdgeS002G028082F02LogP2 * (q11EdgeS002G028082F02LogY ^ 2)) = q11EdgeS002G028082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F02LogY ^ 2) 2 q11EdgeS002G028082F02LogP2 q11EdgeS002G028082F02LogP3 q11EdgeS002G028082F02LogP2_exact hBridge19
theorem q11EdgeS002G028082F02LogP4_exact : (q11EdgeS002G028082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G028082F02LogP4 := by
  have hBridge1 : q11EdgeS002G028082F02LogP4 = N3.frac (135732625767114341470995459882280510340925934085374557500221802837999666147040777394403521) (727231344650770416729239547863003063559007002882502608949576662026489841956512792656941236041921) := rfl
  have hBridge2 : q11EdgeS002G028082F02LogP3 = N3.frac (7071526740972855849021516326150710779342762196590692577187429160209) (787507034690451957408588485997821007429231129072078566153067792346715409) := rfl
  have hBridge3 : q11EdgeS002G028082F02LogY = N3.frac (-138543301063) (960968326713) := rfl
  have hInt4 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138543301063 : Int) * (-138543301063 : Int) * (923460124945583109384369 : Int) = (19194246269433056929969 : Int) * 960968326713 * 960968326713 := rfl
  have hBridge8 : (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) = N3.frac (19194246269433056929969) (923460124945583109384369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F02LogY ^ 2) = (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) := pow_two q11EdgeS002G028082F02LogY
  have hBridge10 : (q11EdgeS002G028082F02LogY ^ 2) = N3.frac (19194246269433056929969) (923460124945583109384369) := hBridge9.trans hBridge8
  have hInt11 : (787507034690451957408588485997821007429231129072078566153067792346715409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (727231344650770416729239547863003063559007002882502608949576662026489841956512792656941236041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7071526740972855849021516326150710779342762196590692577187429160209 : Int) * (19194246269433056929969 : Int) * (727231344650770416729239547863003063559007002882502608949576662026489841956512792656941236041921 : Int) = (135732625767114341470995459882280510340925934085374557500221802837999666147040777394403521 : Int) * 787507034690451957408588485997821007429231129072078566153067792346715409 * 923460124945583109384369 := rfl
  have hBridge15 : (q11EdgeS002G028082F02LogP3 * (q11EdgeS002G028082F02LogY ^ 2)) = N3.frac (135732625767114341470995459882280510340925934085374557500221802837999666147040777394403521) (727231344650770416729239547863003063559007002882502608949576662026489841956512792656941236041921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (727231344650770416729239547863003063559007002882502608949576662026489841956512792656941236041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (727231344650770416729239547863003063559007002882502608949576662026489841956512792656941236041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (135732625767114341470995459882280510340925934085374557500221802837999666147040777394403521 : Int) * 727231344650770416729239547863003063559007002882502608949576662026489841956512792656941236041921 = (135732625767114341470995459882280510340925934085374557500221802837999666147040777394403521 : Int) * 727231344650770416729239547863003063559007002882502608949576662026489841956512792656941236041921 := rfl
  have hBridge19 : (q11EdgeS002G028082F02LogP3 * (q11EdgeS002G028082F02LogY ^ 2)) = q11EdgeS002G028082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F02LogY ^ 2) 3 q11EdgeS002G028082F02LogP3 q11EdgeS002G028082F02LogP4 q11EdgeS002G028082F02LogP3_exact hBridge19
theorem q11EdgeS002G028082F02LogP5_exact : (q11EdgeS002G028082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G028082F02LogP5 := by
  have hBridge1 : q11EdgeS002G028082F02LogP5 = N3.frac (2605285445770787665887384297839022298137691228274264470317984265610236620339665593768073742427388672886224020849) (671569148395544861844966421903404661268434306887949287966420315424584970350092043235183126637791365865782359468586132849) := rfl
  have hBridge2 : q11EdgeS002G028082F02LogP4 = N3.frac (135732625767114341470995459882280510340925934085374557500221802837999666147040777394403521) (727231344650770416729239547863003063559007002882502608949576662026489841956512792656941236041921) := rfl
  have hBridge3 : q11EdgeS002G028082F02LogY = N3.frac (-138543301063) (960968326713) := rfl
  have hInt4 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138543301063 : Int) * (-138543301063 : Int) * (923460124945583109384369 : Int) = (19194246269433056929969 : Int) * 960968326713 * 960968326713 := rfl
  have hBridge8 : (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) = N3.frac (19194246269433056929969) (923460124945583109384369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F02LogY ^ 2) = (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) := pow_two q11EdgeS002G028082F02LogY
  have hBridge10 : (q11EdgeS002G028082F02LogY ^ 2) = N3.frac (19194246269433056929969) (923460124945583109384369) := hBridge9.trans hBridge8
  have hInt11 : (727231344650770416729239547863003063559007002882502608949576662026489841956512792656941236041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (671569148395544861844966421903404661268434306887949287966420315424584970350092043235183126637791365865782359468586132849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (135732625767114341470995459882280510340925934085374557500221802837999666147040777394403521 : Int) * (19194246269433056929969 : Int) * (671569148395544861844966421903404661268434306887949287966420315424584970350092043235183126637791365865782359468586132849 : Int) = (2605285445770787665887384297839022298137691228274264470317984265610236620339665593768073742427388672886224020849 : Int) * 727231344650770416729239547863003063559007002882502608949576662026489841956512792656941236041921 * 923460124945583109384369 := rfl
  have hBridge15 : (q11EdgeS002G028082F02LogP4 * (q11EdgeS002G028082F02LogY ^ 2)) = N3.frac (2605285445770787665887384297839022298137691228274264470317984265610236620339665593768073742427388672886224020849) (671569148395544861844966421903404661268434306887949287966420315424584970350092043235183126637791365865782359468586132849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (671569148395544861844966421903404661268434306887949287966420315424584970350092043235183126637791365865782359468586132849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (671569148395544861844966421903404661268434306887949287966420315424584970350092043235183126637791365865782359468586132849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2605285445770787665887384297839022298137691228274264470317984265610236620339665593768073742427388672886224020849 : Int) * 671569148395544861844966421903404661268434306887949287966420315424584970350092043235183126637791365865782359468586132849 = (2605285445770787665887384297839022298137691228274264470317984265610236620339665593768073742427388672886224020849 : Int) * 671569148395544861844966421903404661268434306887949287966420315424584970350092043235183126637791365865782359468586132849 := rfl
  have hBridge19 : (q11EdgeS002G028082F02LogP4 * (q11EdgeS002G028082F02LogY ^ 2)) = q11EdgeS002G028082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F02LogY ^ 2) 4 q11EdgeS002G028082F02LogP4 q11EdgeS002G028082F02LogP5 q11EdgeS002G028082F02LogP4_exact hBridge19
theorem q11EdgeS002G028082F02LogP6_exact : (q11EdgeS002G028082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G028082F02LogP6 := by
  have hBridge1 : q11EdgeS002G028082F02LogP6 = N3.frac (50006490448294179901988559574418000460747049223977371707482344475237469449435411971034472885937071551461672274260729827282650988923681) (620167329686948702673387594958740392743641318232487445287636240771944538694337043175120724434623925445312324863237314035544176336225430838037281) := rfl
  have hBridge2 : q11EdgeS002G028082F02LogP5 = N3.frac (2605285445770787665887384297839022298137691228274264470317984265610236620339665593768073742427388672886224020849) (671569148395544861844966421903404661268434306887949287966420315424584970350092043235183126637791365865782359468586132849) := rfl
  have hBridge3 : q11EdgeS002G028082F02LogY = N3.frac (-138543301063) (960968326713) := rfl
  have hInt4 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138543301063 : Int) * (-138543301063 : Int) * (923460124945583109384369 : Int) = (19194246269433056929969 : Int) * 960968326713 * 960968326713 := rfl
  have hBridge8 : (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) = N3.frac (19194246269433056929969) (923460124945583109384369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F02LogY ^ 2) = (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) := pow_two q11EdgeS002G028082F02LogY
  have hBridge10 : (q11EdgeS002G028082F02LogY ^ 2) = N3.frac (19194246269433056929969) (923460124945583109384369) := hBridge9.trans hBridge8
  have hInt11 : (671569148395544861844966421903404661268434306887949287966420315424584970350092043235183126637791365865782359468586132849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (620167329686948702673387594958740392743641318232487445287636240771944538694337043175120724434623925445312324863237314035544176336225430838037281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2605285445770787665887384297839022298137691228274264470317984265610236620339665593768073742427388672886224020849 : Int) * (19194246269433056929969 : Int) * (620167329686948702673387594958740392743641318232487445287636240771944538694337043175120724434623925445312324863237314035544176336225430838037281 : Int) = (50006490448294179901988559574418000460747049223977371707482344475237469449435411971034472885937071551461672274260729827282650988923681 : Int) * 671569148395544861844966421903404661268434306887949287966420315424584970350092043235183126637791365865782359468586132849 * 923460124945583109384369 := rfl
  have hBridge15 : (q11EdgeS002G028082F02LogP5 * (q11EdgeS002G028082F02LogY ^ 2)) = N3.frac (50006490448294179901988559574418000460747049223977371707482344475237469449435411971034472885937071551461672274260729827282650988923681) (620167329686948702673387594958740392743641318232487445287636240771944538694337043175120724434623925445312324863237314035544176336225430838037281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (620167329686948702673387594958740392743641318232487445287636240771944538694337043175120724434623925445312324863237314035544176336225430838037281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (620167329686948702673387594958740392743641318232487445287636240771944538694337043175120724434623925445312324863237314035544176336225430838037281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50006490448294179901988559574418000460747049223977371707482344475237469449435411971034472885937071551461672274260729827282650988923681 : Int) * 620167329686948702673387594958740392743641318232487445287636240771944538694337043175120724434623925445312324863237314035544176336225430838037281 = (50006490448294179901988559574418000460747049223977371707482344475237469449435411971034472885937071551461672274260729827282650988923681 : Int) * 620167329686948702673387594958740392743641318232487445287636240771944538694337043175120724434623925445312324863237314035544176336225430838037281 := rfl
  have hBridge19 : (q11EdgeS002G028082F02LogP5 * (q11EdgeS002G028082F02LogY ^ 2)) = q11EdgeS002G028082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F02LogY ^ 2) 5 q11EdgeS002G028082F02LogP5 q11EdgeS002G028082F02LogP6 q11EdgeS002G028082F02LogP5_exact hBridge19
def q11EdgeS002G028082F02LogPositive : QI := ⟨((54552472849 : Rat) / 17179869184), ((3491358262391 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G028082F02LogPositive_exact : logPos q11EdgeS002G028082F02LogArgument q11EdgeS002G028082F02LogK = q11EdgeS002G028082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G028082F02LogArgument q11EdgeS002G028082F02LogK q11EdgeS002G028082F02LogDown q11EdgeS002G028082F02LogUp q11EdgeS002G028082F02LogY q11EdgeS002G028082F02LogH0 q11EdgeS002G028082F02LogP6 q11EdgeS002G028082F02LogPositive
    q11EdgeS002G028082F02LogDown_exact q11EdgeS002G028082F02LogUp_exact q11EdgeS002G028082F02LogY_exact q11EdgeS002G028082F02LogH0_exact q11EdgeS002G028082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F02LogDown = N3.frac (411212512825) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G028082F02LogUp = N3.frac (822425025651) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G028082F02LogY = N3.frac (-138543301063) (960968326713) := rfl
  have hBridge7 : q11EdgeS002G028082F02LogH0 = N3.frac (86789386840335836293384534436060663592392887407411229064128815365588499177642823875973421347822736599283696647273739468996) (86184707377428257270104024144270264862782402717286825289023940479488404528261812215181834585183225286108736131801887048955) := rfl
  have hBridge8 : q11EdgeS002G028082F02LogP6 = N3.frac (50006490448294179901988559574418000460747049223977371707482344475237469449435411971034472885937071551461672274260729827282650988923681) (620167329686948702673387594958740392743641318232487445287636240771944538694337043175120724434623925445312324863237314035544176336225430838037281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (411212512825 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411212512824 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G028082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (960968326713 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 960968326712 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-138543301063 : Int) * 1 < (0 : Int) * 960968326713 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138543301062 rfl
  have hBridge16 : q11EdgeS002G028082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G028082F02LogY) = N3.frac (138543301063) (960968326713) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-138543301063) (960968326713))
  have hInt18 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (86184707377428257270104024144270264862782402717286825289023940479488404528261812215181834585183225286108736131801887048955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82820774036736778934055541361367148131629324088652824897273308687571678997809805802800311476357076465708422843548903623050111865234915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-138543301063 : Int) * (86789386840335836293384534436060663592392887407411229064128815365588499177642823875973421347822736599283696647273739468996 : Int) * (82820774036736778934055541361367148131629324088652824897273308687571678997809805802800311476357076465708422843548903623050111865234915 : Int) = (-12024088150093818079622255549603243439812450916664835445678454201008267851738497666930470285977556636231109974750809405426938582342748 : Int) * 960968326713 * 86184707377428257270104024144270264862782402717286825289023940479488404528261812215181834585183225286108736131801887048955 := rfl
  have hBridge22 : (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogH0) = N3.frac (-12024088150093818079622255549603243439812450916664835445678454201008267851738497666930470285977556636231109974750809405426938582342748) (82820774036736778934055541361367148131629324088652824897273308687571678997809805802800311476357076465708422843548903623050111865234915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (82820774036736778934055541361367148131629324088652824897273308687571678997809805802800311476357076465708422843548903623050111865234915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82820774036736778934055541361367148131629324088652824897273308687571678997809805802800311476357076465708422843548903623050111865234915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12024088150093818079622255549603243439812450916664835445678454201008267851738497666930470285977556636231109974750809405426938582342748 : Int) * (82820774036736778934055541361367148131629324088652824897273308687571678997809805802800311476357076465708422843548903623050111865234915 : Int) = (-24048176300187636159244511099206486879624901833329670891356908402016535703476995333860940571955113272462219949501618810853877164685496 : Int) * 1 * 82820774036736778934055541361367148131629324088652824897273308687571678997809805802800311476357076465708422843548903623050111865234915 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogH0)) = N3.frac (-24048176300187636159244511099206486879624901833329670891356908402016535703476995333860940571955113272462219949501618810853877164685496) (82820774036736778934055541361367148131629324088652824897273308687571678997809805802800311476357076465708422843548903623050111865234915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (620167329686948702673387594958740392743641318232487445287636240771944538694337043175120724434623925445312324863237314035544176336225430838037281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (595961161091336504922711426882792149489021444752522999013839935281633130784335750148847799191708926596617448213501028236961396540214363158786195235682187353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (138543301063 : Int) * (50006490448294179901988559574418000460747049223977371707482344475237469449435411971034472885937071551461672274260729827282650988923681 : Int) * (595961161091336504922711426882792149489021444752522999013839935281633130784335750148847799191708926596617448213501028236961396540214363158786195235682187353 : Int) = (6928064261282054400951884841500304190839751154526377526769184820389899478351395136076463212587890162826726959598344198219324307155208215113172903 : Int) * 960968326713 * 620167329686948702673387594958740392743641318232487445287636240771944538694337043175120724434623925445312324863237314035544176336225430838037281 := rfl
  have hBridge32 : ((-q11EdgeS002G028082F02LogY) * q11EdgeS002G028082F02LogP6) = N3.frac (6928064261282054400951884841500304190839751154526377526769184820389899478351395136076463212587890162826726959598344198219324307155208215113172903) (595961161091336504922711426882792149489021444752522999013839935281633130784335750148847799191708926596617448213501028236961396540214363158786195235682187353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (960968326713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-138543301063 : Int) * (-138543301063 : Int) * (923460124945583109384369 : Int) = (19194246269433056929969 : Int) * 960968326713 * 960968326713 := rfl
  have hBridge37 : (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) = N3.frac (19194246269433056929969) (923460124945583109384369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G028082F02LogY ^ 2) = (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogY) := pow_two q11EdgeS002G028082F02LogY
  have hBridge39 : (q11EdgeS002G028082F02LogY ^ 2) = N3.frac (19194246269433056929969) (923460124945583109384369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 923460124945583109384369 - (19194246269433056929969 : Int) * 1) * (923460124945583109384369 : Int) = (904265878676150052454400 : Int) * 1 * 923460124945583109384369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G028082F02LogY ^ 2)) = N3.frac (904265878676150052454400) (923460124945583109384369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (595961161091336504922711426882792149489021444752522999013839935281633130784335750148847799191708926596617448213501028236961396540214363158786195235682187353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (923460124945583109384369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (583574026028327208054149773393007771654144698538729602450854025842499620448233335820839201548984021550060722849327697447970988310585543620743472215805132800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (904265878676150052454400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6928064261282054400951884841500304190839751154526377526769184820389899478351395136076463212587890162826726959598344198219324307155208215113172903 : Int) * 923460124945583109384369 * (583574026028327208054149773393007771654144698538729602450854025842499620448233335820839201548984021550060722849327697447970988310585543620743472215805132800 : Int) = (6928064261282054400951884841500304190839751154526377526769184820389899478351395136076463212587890162826726959598344198219324307155208215113172903 : Int) * 595961161091336504922711426882792149489021444752522999013839935281633130784335750148847799191708926596617448213501028236961396540214363158786195235682187353 * (904265878676150052454400 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G028082F02LogY) * q11EdgeS002G028082F02LogP6) / ((1 : Rat) - (q11EdgeS002G028082F02LogY ^ 2))) = N3.frac (6928064261282054400951884841500304190839751154526377526769184820389899478351395136076463212587890162826726959598344198219324307155208215113172903) (583574026028327208054149773393007771654144698538729602450854025842499620448233335820839201548984021550060722849327697447970988310585543620743472215805132800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (583574026028327208054149773393007771654144698538729602450854025842499620448233335820839201548984021550060722849327697447970988310585543620743472215805132800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (291787013014163604027074886696503885827072349269364801225427012921249810224116667910419600774492010775030361424663848723985494155292771810371736107902566400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6928064261282054400951884841500304190839751154526377526769184820389899478351395136076463212587890162826726959598344198219324307155208215113172903 : Int) * (291787013014163604027074886696503885827072349269364801225427012921249810224116667910419600774492010775030361424663848723985494155292771810371736107902566400 : Int) = (6928064261282054400951884841500304190839751154526377526769184820389899478351395136076463212587890162826726959598344198219324307155208215113172903 : Int) * 1 * 583574026028327208054149773393007771654144698538729602450854025842499620448233335820839201548984021550060722849327697447970988310585543620743472215805132800 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G028082F02LogY) * q11EdgeS002G028082F02LogP6) / ((1 : Rat) - (q11EdgeS002G028082F02LogY ^ 2)))) = N3.frac (6928064261282054400951884841500304190839751154526377526769184820389899478351395136076463212587890162826726959598344198219324307155208215113172903) (291787013014163604027074886696503885827072349269364801225427012921249810224116667910419600774492010775030361424663848723985494155292771810371736107902566400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G028082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G028082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G028082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G028082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((822425025651 : Int) * 549755813888 - (411212512825 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G028082F02LogUp - q11EdgeS002G028082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (822425025650 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (411212512825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (822425025650 : Int) = (1 : Int) * 1099511627776 * (411212512825 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G028082F02LogUp - q11EdgeS002G028082F02LogDown) / q11EdgeS002G028082F02LogDown) = N3.frac (1) (822425025650) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (82820774036736778934055541361367148131629324088652824897273308687571678997809805802800311476357076465708422843548903623050111865234915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (291787013014163604027074886696503885827072349269364801225427012921249810224116667910419600774492010775030361424663848723985494155292771810371736107902566400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (22467600002090597510084766275630799208684570893741089694357879994936235387256983429102309259635884829677337829699116351746883049957543429398623680308497612800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-24048176300187636159244511099206486879624901833329670891356908402016535703476995333860940571955113272462219949501618810853877164685496 : Int) * 291787013014163604027074886696503885827072349269364801225427012921249810224116667910419600774492010775030361424663848723985494155292771810371736107902566400 - (6928064261282054400951884841500304190839751154526377526769184820389899478351395136076463212587890162826726959598344198219324307155208215113172903 : Int) * 82820774036736778934055541361367148131629324088652824897273308687571678997809805802800311476357076465708422843548903623050111865234915) * (22467600002090597510084766275630799208684570893741089694357879994936235387256983429102309259635884829677337829699116351746883049957543429398623680308497612800 : Int) = (-6523783582327902961045212615505360320606495804551097018466392595635403845581503120938399632175465173803849598898504172183838555900401001029311172867378728251 : Int) * 82820774036736778934055541361367148131629324088652824897273308687571678997809805802800311476357076465708422843548903623050111865234915 * 291787013014163604027074886696503885827072349269364801225427012921249810224116667910419600774492010775030361424663848723985494155292771810371736107902566400 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082F02LogY) * q11EdgeS002G028082F02LogP6) / ((1 : Rat) - (q11EdgeS002G028082F02LogY ^ 2))))) = N3.frac (-6523783582327902961045212615505360320606495804551097018466392595635403845581503120938399632175465173803849598898504172183838555900401001029311172867378728251) (22467600002090597510084766275630799208684570893741089694357879994936235387256983429102309259635884829677337829699116351746883049957543429398623680308497612800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G028082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (22467600002090597510084766275630799208684570893741089694357879994936235387256983429102309259635884829677337829699116351746883049957543429398623680308497612800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (85707092293131246605242791273616024813402446341480597283774871806855145978000577656182515181106128042897559469982591063487560462789701192469114991411200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6523783582327902961045212615505360320606495804551097018466392595635403845581503120938399632175465173803849598898504172183838555900401001029311172867378728251 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 22467600002090597510084766275630799208684570893741089694357879994936235387256983429102309259635884829677337829699116351746883049957543429398623680308497612800) * (85707092293131246605242791273616024813402446341480597283774871806855145978000577656182515181106128042897559469982591063487560462789701192469114991411200000000000000000000 : Int) = (272151887491839187840447316197630755589120049159209773459008686213214075894809915391999665708010532430093704728962234279483476758540778836881870071437998497069108768724477 : Int) * 22467600002090597510084766275630799208684570893741089694357879994936235387256983429102309259635884829677337829699116351746883049957543429398623680308497612800 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082F02LogY) * q11EdgeS002G028082F02LogP6) / ((1 : Rat) - (q11EdgeS002G028082F02LogY ^ 2))))) + ((q11EdgeS002G028082F02LogK : Rat) * L2.lo)) = N3.frac (272151887491839187840447316197630755589120049159209773459008686213214075894809915391999665708010532430093704728962234279483476758540778836881870071437998497069108768724477) (85707092293131246605242791273616024813402446341480597283774871806855145978000577656182515181106128042897559469982591063487560462789701192469114991411200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (82820774036736778934055541361367148131629324088652824897273308687571678997809805802800311476357076465708422843548903623050111865234915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (291787013014163604027074886696503885827072349269364801225427012921249810224116667910419600774492010775030361424663848723985494155292771810371736107902566400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (22467600002090597510084766275630799208684570893741089694357879994936235387256983429102309259635884829677337829699116351746883049957543429398623680308497612800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-24048176300187636159244511099206486879624901833329670891356908402016535703476995333860940571955113272462219949501618810853877164685496 : Int) * 291787013014163604027074886696503885827072349269364801225427012921249810224116667910419600774492010775030361424663848723985494155292771810371736107902566400 + (6928064261282054400951884841500304190839751154526377526769184820389899478351395136076463212587890162826726959598344198219324307155208215113172903 : Int) * 82820774036736778934055541361367148131629324088652824897273308687571678997809805802800311476357076465708422843548903623050111865234915) * (22467600002090597510084766275630799208684570893741089694357879994936235387256983429102309259635884829677337829699116351746883049957543429398623680308497612800 : Int) = (-6523783581260981064807776237758770055015448959161775340669330456512949383241458601272284781219689839065314513823188220405693549374625057727409107739950101189 : Int) * 82820774036736778934055541361367148131629324088652824897273308687571678997809805802800311476357076465708422843548903623050111865234915 * 291787013014163604027074886696503885827072349269364801225427012921249810224116667910419600774492010775030361424663848723985494155292771810371736107902566400 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082F02LogY) * q11EdgeS002G028082F02LogP6) / ((1 : Rat) - (q11EdgeS002G028082F02LogY ^ 2))))) = N3.frac (-6523783581260981064807776237758770055015448959161775340669330456512949383241458601272284781219689839065314513823188220405693549374625057727409107739950101189) (22467600002090597510084766275630799208684570893741089694357879994936235387256983429102309259635884829677337829699116351746883049957543429398623680308497612800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (22467600002090597510084766275630799208684570893741089694357879994936235387256983429102309259635884829677337829699116351746883049957543429398623680308497612800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (822425025650 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (22467600002090597510084766275630799208684570893741089694357879994936235387256983429102309259635884829677337829699116351746883049957543429398623680308497612800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6523783581260981064807776237758770055015448959161775340669330456512949383241458601272284781219689839065314513823188220405693549374625057727409107739950101189 : Int) * 822425025650 + (1 : Int) * 22467600002090597510084766275630799208684570893741089694357879994936235387256983429102309259635884829677337829699116351746883049957543429398623680308497612800) * (22467600002090597510084766275630799208684570893741089694357879994936235387256983429102309259635884829677337829699116351746883049957543429398623680308497612800 : Int) = (-6523783581233662343585336017490060912682420052736881738097399661942826880555749823573617017644562412786179758958159949691982302093653066004120107859066401477 : Int) * 22467600002090597510084766275630799208684570893741089694357879994936235387256983429102309259635884829677337829699116351746883049957543429398623680308497612800 * 822425025650 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082F02LogY) * q11EdgeS002G028082F02LogP6) / ((1 : Rat) - (q11EdgeS002G028082F02LogY ^ 2))))) + ((q11EdgeS002G028082F02LogUp - q11EdgeS002G028082F02LogDown) / q11EdgeS002G028082F02LogDown)) = N3.frac (-6523783581233662343585336017490060912682420052736881738097399661942826880555749823573617017644562412786179758958159949691982302093653066004120107859066401477) (22467600002090597510084766275630799208684570893741089694357879994936235387256983429102309259635884829677337829699116351746883049957543429398623680308497612800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G028082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (22467600002090597510084766275630799208684570893741089694357879994936235387256983429102309259635884829677337829699116351746883049957543429398623680308497612800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (85707092293131246605242791273616024813402446341480597283774871806855145978000577656182515181106128042897559469982591063487560462789701192469114991411200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6523783581233662343585336017490060912682420052736881738097399661942826880555749823573617017644562412786179758958159949691982302093653066004120107859066401477 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 22467600002090597510084766275630799208684570893741089694357879994936235387256983429102309259635884829677337829699116351746883049957543429398623680308497612800) * (85707092293131246605242791273616024813402446341480597283774871806855145978000577656182515181106128042897559469982591063487560462789701192469114991411200000000000000000000 : Int) = (272151887496013384532235854550695301775469916343628906746104388530113499164072392112197205195724108472891485285597227438358915231117849137113519394932337653872213621025283 : Int) * 22467600002090597510084766275630799208684570893741089694357879994936235387256983429102309259635884829677337829699116351746883049957543429398623680308497612800 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082F02LogY) * q11EdgeS002G028082F02LogP6) / ((1 : Rat) - (q11EdgeS002G028082F02LogY ^ 2))))) + ((q11EdgeS002G028082F02LogUp - q11EdgeS002G028082F02LogDown) / q11EdgeS002G028082F02LogDown)) + ((q11EdgeS002G028082F02LogK : Rat) * L2.hi)) = N3.frac (272151887496013384532235854550695301775469916343628906746104388530113499164072392112197205195724108472891485285597227438358915231117849137113519394932337653872213621025283) (85707092293131246605242791273616024813402446341480597283774871806855145978000577656182515181106128042897559469982591063487560462789701192469114991411200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (85707092293131246605242791273616024813402446341480597283774871806855145978000577656182515181106128042897559469982591063487560462789701192469114991411200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3491358262336 : Int) * 85707092293131246605242791273616024813402446341480597283774871806855145978000577656182515181106128042897559469982591063487560462789701192469114991411200000000000000000000 ≤ (272151887491839187840447316197630755589120049159209773459008686213214075894809915391999665708010532430093704728962234279483476758540778836881870071437998497069108768724477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45032642410084115985174276589571383876699587623204671411278913246337733468775720289876492512822517177934816275932697961848707079160540708556336123334147465844825524273152 rfl
  have hInt115 : (272151887491839187840447316197630755589120049159209773459008686213214075894809915391999665708010532430093704728962234279483476758540778836881870071437998497069108768724477 : Int) * 1099511627776 < ((3491358262336 : Int)+1) * 85707092293131246605242791273616024813402446341480597283774871806855145978000577656182515181106128042897559469982591063487560462789701192469114991411200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40674449883047130620068514684044640936702858718275925872495958560517412509224857366306022668283610864962743194049893101638853383629160483912778868077052534155174475726847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082F02LogY) * q11EdgeS002G028082F02LogP6) / ((1 : Rat) - (q11EdgeS002G028082F02LogY ^ 2))))) + ((q11EdgeS002G028082F02LogK : Rat) * L2.lo))) = N3.frac (3491358262336) 1099511627776 := root129_rdn_cert (3491358262336 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (85707092293131246605242791273616024813402446341480597283774871806855145978000577656182515181106128042897559469982591063487560462789701192469114991411200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3491358262391 : Int)-1) * 85707092293131246605242791273616024813402446341480597283774871806855145978000577656182515181106128042897559469982591063487560462789701192469114991411200000000000000000000 < (272151887496013384532235854550695301775469916343628906746104388530113499164072392112197205195724108472891485285597227438358915231117849137113519394932337653872213621025283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6427457826606776659868923162581543735054710716953608035455307738557176278446865262011820003635943887251290094630317142470145509402453863694173205126467949908089381060607 rfl
  have hInt119 : (272151887496013384532235854550695301775469916343628906746104388530113499164072392112197205195724108472891485285597227438358915231117849137113519394932337653872213621025283 : Int) * 1099511627776 ≤ (3491358262391 : Int) * 85707092293131246605242791273616024813402446341480597283774871806855145978000577656182515181106128042897559469982591063487560462789701192469114991411200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79279634466524469945373868111034481078347735624526989248319564068297969699553712394170695177470184155646269375352273921017414953387247328774941786284732050091910618939392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082F02LogY) * q11EdgeS002G028082F02LogP6) / ((1 : Rat) - (q11EdgeS002G028082F02LogY ^ 2))))) + ((q11EdgeS002G028082F02LogUp - q11EdgeS002G028082F02LogDown) / q11EdgeS002G028082F02LogDown)) + ((q11EdgeS002G028082F02LogK : Rat) * L2.hi))) = N3.frac (3491358262391) 1099511627776 := root129_rup_cert (3491358262391 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G028082F02LogPositive.lo = N3.frac (54552472849) (17179869184) := rfl
  have hBridge122 : q11EdgeS002G028082F02LogPositive.hi = N3.frac (3491358262391) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3491358262336 : Int) * 17179869184 = (54552472849 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082F02LogY) * q11EdgeS002G028082F02LogP6) / ((1 : Rat) - (q11EdgeS002G028082F02LogY ^ 2))))) + ((q11EdgeS002G028082F02LogK : Rat) * L2.lo))) = q11EdgeS002G028082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3491358262391 : Int) * 1099511627776 = (3491358262391 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G028082F02LogY * q11EdgeS002G028082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082F02LogY) * q11EdgeS002G028082F02LogP6) / ((1 : Rat) - (q11EdgeS002G028082F02LogY ^ 2))))) + ((q11EdgeS002G028082F02LogUp - q11EdgeS002G028082F02LogDown) / q11EdgeS002G028082F02LogDown)) + ((q11EdgeS002G028082F02LogK : Rat) * L2.hi))) = q11EdgeS002G028082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G028082F02LogValue : QI := ⟨((54552472849 : Rat) / 17179869184), ((3491358262391 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G028082F02LogValue_exact : logI q11EdgeS002G028082F02LogArgument = q11EdgeS002G028082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G028082F02LogArgument q11EdgeS002G028082F02LogK q11EdgeS002G028082F02LogPositive q11EdgeS002G028082F02LogValue q11EdgeS002G028082F02LogK_exact q11EdgeS002G028082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F02LogArgument = N3.frac (148131948189526107431952334672841849344361) (6188740401847984058415342056634025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6188740401847984058415342056634025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6188740401847984058415342056634024999999 rfl
  have hInt7 : (0 : Int) * 6188740401847984058415342056634025000000 < (148131948189526107431952334672841849344361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148131948189526107431952334672841849344360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G028082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082F02LogPositive.lo = N3.frac (54552472849) (17179869184) := rfl
  have hBridge10 : q11EdgeS002G028082F02LogPositive.hi = N3.frac (3491358262391) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G028082F02LogValue.lo = N3.frac (54552472849) (17179869184) := rfl
  have hBridge12 : q11EdgeS002G028082F02LogValue.hi = N3.frac (3491358262391) (1099511627776) := rfl
  have hInt13 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (54552472849 : Int) * 17179869184 = (54552472849 : Int) * 17179869184 := rfl
  have hBridge16 : q11EdgeS002G028082F02LogPositive.lo = q11EdgeS002G028082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3491358262391 : Int) * 1099511627776 = (3491358262391 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G028082F02LogPositive.hi = q11EdgeS002G028082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G028082F02AtanMagnitude : Rat := ((384589728454470911981 : Rat) / 14922766393750000000)
def q11EdgeS002G028082F02AtanReduced : Rat := ((14922766393750000000 : Rat) / 384589728454470911981)
def q11EdgeS002G028082F02AtanRatio : Rat := ((14922766393750000000 : Rat) / 384589728454470911981)
def q11EdgeS002G028082F02AtanDown : Rat := ((42663009317 : Rat) / 1099511627776)
def q11EdgeS002G028082F02AtanUp : Rat := ((21331504659 : Rat) / 549755813888)
def q11EdgeS002G028082F02AtanIndex : Nat := 0
theorem q11EdgeS002G028082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G028082F02AtanArgument = q11EdgeS002G028082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G028082F02AtanArgument = N3.frac (384589728454470911981) (14922766393750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt5 : (0 : Int) * 14922766393750000000 ≤ (384589728454470911981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384589728454470911981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G028082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G028082F02AtanMagnitude = N3.frac (384589728454470911981) (14922766393750000000) := rfl
  have hInt8 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (384589728454470911981 : Int) * 14922766393750000000 = (384589728454470911981 : Int) * 14922766393750000000 := rfl
  have hBridge11 : q11EdgeS002G028082F02AtanArgument = q11EdgeS002G028082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G028082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G028082F02AtanMagnitude = q11EdgeS002G028082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G028082F02AtanMagnitude = N3.frac (384589728454470911981) (14922766393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt5 : (1 : Int) * 14922766393750000000 < (384589728454470911981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369666962060720911980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G028082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (384589728454470911981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (384589728454470911981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14922766393750000000 * (384589728454470911981 : Int) = (14922766393750000000 : Int) * 1 * (384589728454470911981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G028082F02AtanMagnitude) = N3.frac (14922766393750000000) (384589728454470911981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G028082F02AtanReduced = N3.frac (14922766393750000000) (384589728454470911981) := rfl
  have hInt14 : (384589728454470911981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (384589728454470911981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14922766393750000000 : Int) * 384589728454470911981 = (14922766393750000000 : Int) * 384589728454470911981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G028082F02AtanMagnitude) = q11EdgeS002G028082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G028082F02AtanIndex_exact : atIdx q11EdgeS002G028082F02AtanReduced = q11EdgeS002G028082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G028082F02AtanReduced = N3.frac (14922766393750000000) (384589728454470911981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (384589728454470911981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384589728454470911980 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (14922766393750000000 : Int) * 8 < (1 : Int) * 384589728454470911981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265207597304470911980 rfl
  have hBridge13 : q11EdgeS002G028082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G028082F02AtanIndex]
theorem q11EdgeS002G028082F02AtanRatio_exact : (q11EdgeS002G028082F02AtanReduced - (q11EdgeS002G028082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G028082F02AtanReduced * ((q11EdgeS002G028082F02AtanIndex : Rat) / 4)) = q11EdgeS002G028082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G028082F02AtanReduced = N3.frac (14922766393750000000) (384589728454470911981) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G028082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G028082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G028082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G028082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (384589728454470911981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384589728454470911981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14922766393750000000 : Int) * 1 - (0 : Int) * 384589728454470911981) * (384589728454470911981 : Int) = (14922766393750000000 : Int) * 384589728454470911981 * 1 := rfl
  have hBridge16 : (q11EdgeS002G028082F02AtanReduced - ((q11EdgeS002G028082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (14922766393750000000) (384589728454470911981) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (384589728454470911981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14922766393750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 384589728454470911981 * 1 := rfl
  have hBridge22 : (q11EdgeS002G028082F02AtanReduced * ((q11EdgeS002G028082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G028082F02AtanReduced * ((q11EdgeS002G028082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (384589728454470911981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384589728454470911981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14922766393750000000 : Int) * 1 * (384589728454470911981 : Int) = (14922766393750000000 : Int) * 384589728454470911981 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082F02AtanReduced - ((q11EdgeS002G028082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082F02AtanReduced * ((q11EdgeS002G028082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14922766393750000000) (384589728454470911981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G028082F02AtanRatio = N3.frac (14922766393750000000) (384589728454470911981) := rfl
  have hInt35 : (384589728454470911981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (384589728454470911981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14922766393750000000 : Int) * 384589728454470911981 = (14922766393750000000 : Int) * 384589728454470911981 := rfl
  have hBridge38 : ((q11EdgeS002G028082F02AtanReduced - ((q11EdgeS002G028082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082F02AtanReduced * ((q11EdgeS002G028082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G028082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G028082F02AtanDown_exact : rdn q11EdgeS002G028082F02AtanRatio = q11EdgeS002G028082F02AtanDown := by
  have hBridge1 : q11EdgeS002G028082F02AtanRatio = N3.frac (14922766393750000000) (384589728454470911981) := rfl
  have hInt2 : 0 < (384589728454470911981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (42663009317 : Int) * 384589728454470911981 ≤ (14922766393750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 237459324649110073023 rfl
  have hInt4 : (14922766393750000000 : Int) * 1099511627776 < ((42663009317 : Int)+1) * 384589728454470911981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147130403805360838957 rfl
  have hBridge5 : (rdn q11EdgeS002G028082F02AtanRatio) = N3.frac (42663009317) 1099511627776 := root129_rdn_cert (42663009317 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082F02AtanDown = N3.frac (42663009317) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42663009317 : Int) * 1099511627776 = (42663009317 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G028082F02AtanRatio) = q11EdgeS002G028082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G028082F02AtanUp_exact : rup q11EdgeS002G028082F02AtanRatio = q11EdgeS002G028082F02AtanUp := by
  have hBridge1 : q11EdgeS002G028082F02AtanRatio = N3.frac (14922766393750000000) (384589728454470911981) := rfl
  have hInt2 : 0 < (384589728454470911981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((42663009318 : Int)-1) * 384589728454470911981 < (14922766393750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237459324649110073022 rfl
  have hInt4 : (14922766393750000000 : Int) * 1099511627776 ≤ (42663009318 : Int) * 384589728454470911981 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147130403805360838958 rfl
  have hBridge5 : (rup q11EdgeS002G028082F02AtanRatio) = N3.frac (42663009318) 1099511627776 := root129_rup_cert (42663009318 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082F02AtanUp = N3.frac (21331504659) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42663009318 : Int) * 549755813888 = (21331504659 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G028082F02AtanRatio) = q11EdgeS002G028082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G028082F02AtanH0 : Rat := ((8943009494690578293242152762924830926732565492437785080047488456716610797042169830740002661537505617867962161392799478979293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G028082F02AtanH1 : Rat := ((2464838804769080011380528103259762245195059224706234675976912950685262342057778714596047851995093723 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G028082F02AtanH2 : Rat := ((1223109793345021408885860543510679798882079768205576996705380580793827184813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G028082F02AtanH3 : Rat := ((144519439621549239213800619568779360192470695146319 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G028082F02AtanH4 : Rat := ((13281802824485079062509535 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G028082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082F02AtanP1 : Rat := ((1820132363982428806489 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G028082F02AtanP2 : Rat := ((3312881822416264700033352966833401008507121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G028082F02AtanP3 : Rat := ((6029883423028932772940707089730807358639654602545302819687508169 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G028082F02AtanP4 : Rat := ((10975185969296111199934831975558143532506560698877342289554164675922458369413107708641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G028082F02AtanP5 : Rat := ((19976291183441715177858548295261604664040674608115523270606353075808898011174870907875567318275583182171449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G028082F02AtanP6 : Rat := ((36359494095319119424874022389882776160912198046703842118911571186859872901113588003136365863671351773586034522755124304441732561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G028082F02AtanH6_exact : hsum (-q11EdgeS002G028082F02AtanDown ^ 2) 6 0 = q11EdgeS002G028082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G028082F02AtanDown = N3.frac (42663009317) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42663009317 : Int) * (42663009317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1820132363982428806489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F02AtanDown ^ 2) = (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) := pow_two q11EdgeS002G028082F02AtanDown
  have hBridge8 : (q11EdgeS002G028082F02AtanDown ^ 2) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F02AtanDown ^ 2)) = N3.frac (-1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G028082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G028082F02AtanH5_exact : hsum (-q11EdgeS002G028082F02AtanDown ^ 2) 5 1 = q11EdgeS002G028082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G028082F02AtanDown = N3.frac (42663009317) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42663009317 : Int) * (42663009317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1820132363982428806489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F02AtanDown ^ 2) = (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) := pow_two q11EdgeS002G028082F02AtanDown
  have hBridge8 : (q11EdgeS002G028082F02AtanDown ^ 2) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F02AtanDown ^ 2)) = N3.frac (-1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1820132363982428806489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F02AtanDown ^ 2)) * q11EdgeS002G028082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082F02AtanDown ^ 2)) * q11EdgeS002G028082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082F02AtanDown ^ 2)) * q11EdgeS002G028082F02AtanH6)) = q11EdgeS002G028082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F02AtanDown ^ 2) 5 0 q11EdgeS002G028082F02AtanH6 q11EdgeS002G028082F02AtanH5 q11EdgeS002G028082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_427eadd2b98ee1d9 : q11EdgeS002G028082F02AtanH4 = N3.frac (13281802824485079062509535) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G028082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F02AtanH4_exact : hsum (-q11EdgeS002G028082F02AtanDown ^ 2) 4 2 = q11EdgeS002G028082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G028082F02AtanDown = N3.frac (42663009317) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42663009317 : Int) * (42663009317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1820132363982428806489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F02AtanDown ^ 2) = (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) := pow_two q11EdgeS002G028082F02AtanDown
  have hBridge8 : (q11EdgeS002G028082F02AtanDown ^ 2) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F02AtanDown ^ 2)) = N3.frac (-1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F02AtanH4 = N3.frac (13281802824485079062509535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_427eadd2b98ee1d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1820132363982428806489 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1820132363982428806489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F02AtanDown ^ 2)) * q11EdgeS002G028082F02AtanH5) = N3.frac (-1820132363982428806489) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1820132363982428806489 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13281802824485079062509535 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082F02AtanDown ^ 2)) * q11EdgeS002G028082F02AtanH5)) = N3.frac (13281802824485079062509535) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13281802824485079062509535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13281802824485079062509535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082F02AtanDown ^ 2)) * q11EdgeS002G028082F02AtanH5)) = q11EdgeS002G028082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F02AtanDown ^ 2) 4 1 q11EdgeS002G028082F02AtanH5 q11EdgeS002G028082F02AtanH4 q11EdgeS002G028082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6595f57ed49a9666 : q11EdgeS002G028082F02AtanH3 = N3.frac (144519439621549239213800619568779360192470695146319) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G028082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F02AtanH3_exact : hsum (-q11EdgeS002G028082F02AtanDown ^ 2) 3 3 = q11EdgeS002G028082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G028082F02AtanDown = N3.frac (42663009317) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42663009317 : Int) * (42663009317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1820132363982428806489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F02AtanDown ^ 2) = (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) := pow_two q11EdgeS002G028082F02AtanDown
  have hBridge8 : (q11EdgeS002G028082F02AtanDown ^ 2) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F02AtanDown ^ 2)) = N3.frac (-1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F02AtanH3 = N3.frac (144519439621549239213800619568779360192470695146319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6595f57ed49a9666
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F02AtanH4 = N3.frac (13281802824485079062509535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_427eadd2b98ee1d9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1820132363982428806489 : Int) * (13281802824485079062509535 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-24174639172878526909168410018951250495232372615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F02AtanDown ^ 2)) * q11EdgeS002G028082F02AtanH4) = N3.frac (-24174639172878526909168410018951250495232372615) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-24174639172878526909168410018951250495232372615 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144519439621549239213800619568779360192470695146319 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082F02AtanDown ^ 2)) * q11EdgeS002G028082F02AtanH4)) = N3.frac (144519439621549239213800619568779360192470695146319) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144519439621549239213800619568779360192470695146319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144519439621549239213800619568779360192470695146319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082F02AtanDown ^ 2)) * q11EdgeS002G028082F02AtanH4)) = q11EdgeS002G028082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F02AtanDown ^ 2) 3 2 q11EdgeS002G028082F02AtanH4 q11EdgeS002G028082F02AtanH3 q11EdgeS002G028082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bd49caa07096e85c : q11EdgeS002G028082F02AtanH2 = N3.frac (1223109793345021408885860543510679798882079768205576996705380580793827184813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G028082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F02AtanH2_exact : hsum (-q11EdgeS002G028082F02AtanDown ^ 2) 2 4 = q11EdgeS002G028082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G028082F02AtanDown = N3.frac (42663009317) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42663009317 : Int) * (42663009317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1820132363982428806489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F02AtanDown ^ 2) = (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) := pow_two q11EdgeS002G028082F02AtanDown
  have hBridge8 : (q11EdgeS002G028082F02AtanDown ^ 2) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F02AtanDown ^ 2)) = N3.frac (-1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F02AtanH2 = N3.frac (1223109793345021408885860543510679798882079768205576996705380580793827184813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bd49caa07096e85c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F02AtanH3 = N3.frac (144519439621549239213800619568779360192470695146319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6595f57ed49a9666
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1820132363982428806489 : Int) * (144519439621549239213800619568779360192470695146319 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-263044509279786303072924900832546517273314465845388254578503340391663991 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F02AtanDown ^ 2)) * q11EdgeS002G028082F02AtanH3) = N3.frac (-263044509279786303072924900832546517273314465845388254578503340391663991) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-263044509279786303072924900832546517273314465845388254578503340391663991 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223109793345021408885860543510679798882079768205576996705380580793827184813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082F02AtanDown ^ 2)) * q11EdgeS002G028082F02AtanH3)) = N3.frac (1223109793345021408885860543510679798882079768205576996705380580793827184813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223109793345021408885860543510679798882079768205576996705380580793827184813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223109793345021408885860543510679798882079768205576996705380580793827184813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082F02AtanDown ^ 2)) * q11EdgeS002G028082F02AtanH3)) = q11EdgeS002G028082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F02AtanDown ^ 2) 2 3 q11EdgeS002G028082F02AtanH3 q11EdgeS002G028082F02AtanH2 q11EdgeS002G028082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_600d59e2b5daee4f : q11EdgeS002G028082F02AtanH1 = N3.frac (2464838804769080011380528103259762245195059224706234675976912950685262342057778714596047851995093723) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G028082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F02AtanH1_exact : hsum (-q11EdgeS002G028082F02AtanDown ^ 2) 1 5 = q11EdgeS002G028082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G028082F02AtanDown = N3.frac (42663009317) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42663009317 : Int) * (42663009317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1820132363982428806489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F02AtanDown ^ 2) = (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) := pow_two q11EdgeS002G028082F02AtanDown
  have hBridge8 : (q11EdgeS002G028082F02AtanDown ^ 2) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F02AtanDown ^ 2)) = N3.frac (-1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F02AtanH1 = N3.frac (2464838804769080011380528103259762245195059224706234675976912950685262342057778714596047851995093723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_600d59e2b5daee4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F02AtanH2 = N3.frac (1223109793345021408885860543510679798882079768205576996705380580793827184813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bd49caa07096e85c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1820132363982428806489 : Int) * (1223109793345021408885860543510679798882079768205576996705380580793827184813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2226221719571133785721967366070447171064498615699273311920106349401441218861120680473358416651557 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F02AtanDown ^ 2)) * q11EdgeS002G028082F02AtanH2) = N3.frac (-2226221719571133785721967366070447171064498615699273311920106349401441218861120680473358416651557) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2226221719571133785721967366070447171064498615699273311920106349401441218861120680473358416651557 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464838804769080011380528103259762245195059224706234675976912950685262342057778714596047851995093723 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082F02AtanDown ^ 2)) * q11EdgeS002G028082F02AtanH2)) = N3.frac (2464838804769080011380528103259762245195059224706234675976912950685262342057778714596047851995093723) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464838804769080011380528103259762245195059224706234675976912950685262342057778714596047851995093723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464838804769080011380528103259762245195059224706234675976912950685262342057778714596047851995093723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082F02AtanDown ^ 2)) * q11EdgeS002G028082F02AtanH2)) = q11EdgeS002G028082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F02AtanDown ^ 2) 1 4 q11EdgeS002G028082F02AtanH2 q11EdgeS002G028082F02AtanH1 q11EdgeS002G028082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_11d6e6cecf56acb6 : q11EdgeS002G028082F02AtanH0 = N3.frac (8943009494690578293242152762924830926732565492437785080047488456716610797042169830740002661537505617867962161392799478979293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G028082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F02AtanH0_exact : hsum (-q11EdgeS002G028082F02AtanDown ^ 2) 0 6 = q11EdgeS002G028082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G028082F02AtanDown = N3.frac (42663009317) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42663009317 : Int) * (42663009317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1820132363982428806489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F02AtanDown ^ 2) = (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) := pow_two q11EdgeS002G028082F02AtanDown
  have hBridge8 : (q11EdgeS002G028082F02AtanDown ^ 2) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F02AtanDown ^ 2)) = N3.frac (-1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F02AtanH0 = N3.frac (8943009494690578293242152762924830926732565492437785080047488456716610797042169830740002661537505617867962161392799478979293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_11d6e6cecf56acb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F02AtanH1 = N3.frac (2464838804769080011380528103259762245195059224706234675976912950685262342057778714596047851995093723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_600d59e2b5daee4f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1820132363982428806489 : Int) * (2464838804769080011380528103259762245195059224706234675976912950685262342057778714596047851995093723 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4486332880559969915607168065605217819865079715474391910746213696733213246184908651718487578171968057442329492770585568547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F02AtanDown ^ 2)) * q11EdgeS002G028082F02AtanH1) = N3.frac (-4486332880559969915607168065605217819865079715474391910746213696733213246184908651718487578171968057442329492770585568547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4486332880559969915607168065605217819865079715474391910746213696733213246184908651718487578171968057442329492770585568547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943009494690578293242152762924830926732565492437785080047488456716610797042169830740002661537505617867962161392799478979293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082F02AtanDown ^ 2)) * q11EdgeS002G028082F02AtanH1)) = N3.frac (8943009494690578293242152762924830926732565492437785080047488456716610797042169830740002661537505617867962161392799478979293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943009494690578293242152762924830926732565492437785080047488456716610797042169830740002661537505617867962161392799478979293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943009494690578293242152762924830926732565492437785080047488456716610797042169830740002661537505617867962161392799478979293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082F02AtanDown ^ 2)) * q11EdgeS002G028082F02AtanH1)) = q11EdgeS002G028082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F02AtanDown ^ 2) 0 5 q11EdgeS002G028082F02AtanH1 q11EdgeS002G028082F02AtanH0 q11EdgeS002G028082F02AtanH1_exact hBridge33
theorem q11EdgeS002G028082F02AtanP0_exact : (q11EdgeS002G028082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G028082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G028082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7393aa787dabde5e : q11EdgeS002G028082F02AtanP1 = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G028082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F02AtanP1_exact : (q11EdgeS002G028082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G028082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G028082F02AtanP1 = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7393aa787dabde5e
  have hBridge2 : q11EdgeS002G028082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082F02AtanDown = N3.frac (42663009317) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42663009317 : Int) * (42663009317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1820132363982428806489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F02AtanDown ^ 2) = (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) := pow_two q11EdgeS002G028082F02AtanDown
  have hBridge10 : (q11EdgeS002G028082F02AtanDown ^ 2) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1820132363982428806489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1820132363982428806489 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F02AtanP0 * (q11EdgeS002G028082F02AtanDown ^ 2)) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1820132363982428806489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1820132363982428806489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F02AtanP0 * (q11EdgeS002G028082F02AtanDown ^ 2)) = q11EdgeS002G028082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F02AtanDown ^ 2) 0 q11EdgeS002G028082F02AtanP0 q11EdgeS002G028082F02AtanP1 q11EdgeS002G028082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a1193d7a4bc62359 : q11EdgeS002G028082F02AtanP2 = N3.frac (3312881822416264700033352966833401008507121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G028082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F02AtanP2_exact : (q11EdgeS002G028082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G028082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G028082F02AtanP2 = N3.frac (3312881822416264700033352966833401008507121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a1193d7a4bc62359
  have hBridge2 : q11EdgeS002G028082F02AtanP1 = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7393aa787dabde5e
  have hBridge3 : q11EdgeS002G028082F02AtanDown = N3.frac (42663009317) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42663009317 : Int) * (42663009317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1820132363982428806489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F02AtanDown ^ 2) = (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) := pow_two q11EdgeS002G028082F02AtanDown
  have hBridge10 : (q11EdgeS002G028082F02AtanDown ^ 2) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1820132363982428806489 : Int) * (1820132363982428806489 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3312881822416264700033352966833401008507121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F02AtanP1 * (q11EdgeS002G028082F02AtanDown ^ 2)) = N3.frac (3312881822416264700033352966833401008507121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3312881822416264700033352966833401008507121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3312881822416264700033352966833401008507121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F02AtanP1 * (q11EdgeS002G028082F02AtanDown ^ 2)) = q11EdgeS002G028082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F02AtanDown ^ 2) 1 q11EdgeS002G028082F02AtanP1 q11EdgeS002G028082F02AtanP2 q11EdgeS002G028082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_426a15b3f2d9c041 : q11EdgeS002G028082F02AtanP3 = N3.frac (6029883423028932772940707089730807358639654602545302819687508169) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G028082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F02AtanP3_exact : (q11EdgeS002G028082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G028082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G028082F02AtanP3 = N3.frac (6029883423028932772940707089730807358639654602545302819687508169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_426a15b3f2d9c041
  have hBridge2 : q11EdgeS002G028082F02AtanP2 = N3.frac (3312881822416264700033352966833401008507121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a1193d7a4bc62359
  have hBridge3 : q11EdgeS002G028082F02AtanDown = N3.frac (42663009317) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42663009317 : Int) * (42663009317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1820132363982428806489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F02AtanDown ^ 2) = (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) := pow_two q11EdgeS002G028082F02AtanDown
  have hBridge10 : (q11EdgeS002G028082F02AtanDown ^ 2) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3312881822416264700033352966833401008507121 : Int) * (1820132363982428806489 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6029883423028932772940707089730807358639654602545302819687508169 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F02AtanP2 * (q11EdgeS002G028082F02AtanDown ^ 2)) = N3.frac (6029883423028932772940707089730807358639654602545302819687508169) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6029883423028932772940707089730807358639654602545302819687508169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6029883423028932772940707089730807358639654602545302819687508169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F02AtanP2 * (q11EdgeS002G028082F02AtanDown ^ 2)) = q11EdgeS002G028082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F02AtanDown ^ 2) 2 q11EdgeS002G028082F02AtanP2 q11EdgeS002G028082F02AtanP3 q11EdgeS002G028082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b2b75e4bd90de038 : q11EdgeS002G028082F02AtanP4 = N3.frac (10975185969296111199934831975558143532506560698877342289554164675922458369413107708641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G028082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F02AtanP4_exact : (q11EdgeS002G028082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G028082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G028082F02AtanP4 = N3.frac (10975185969296111199934831975558143532506560698877342289554164675922458369413107708641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b2b75e4bd90de038
  have hBridge2 : q11EdgeS002G028082F02AtanP3 = N3.frac (6029883423028932772940707089730807358639654602545302819687508169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_426a15b3f2d9c041
  have hBridge3 : q11EdgeS002G028082F02AtanDown = N3.frac (42663009317) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42663009317 : Int) * (42663009317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1820132363982428806489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F02AtanDown ^ 2) = (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) := pow_two q11EdgeS002G028082F02AtanDown
  have hBridge10 : (q11EdgeS002G028082F02AtanDown ^ 2) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6029883423028932772940707089730807358639654602545302819687508169 : Int) * (1820132363982428806489 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10975185969296111199934831975558143532506560698877342289554164675922458369413107708641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F02AtanP3 * (q11EdgeS002G028082F02AtanDown ^ 2)) = N3.frac (10975185969296111199934831975558143532506560698877342289554164675922458369413107708641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10975185969296111199934831975558143532506560698877342289554164675922458369413107708641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10975185969296111199934831975558143532506560698877342289554164675922458369413107708641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F02AtanP3 * (q11EdgeS002G028082F02AtanDown ^ 2)) = q11EdgeS002G028082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F02AtanDown ^ 2) 3 q11EdgeS002G028082F02AtanP3 q11EdgeS002G028082F02AtanP4 q11EdgeS002G028082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bec4e0c4edeb2793 : q11EdgeS002G028082F02AtanP5 = N3.frac (19976291183441715177858548295261604664040674608115523270606353075808898011174870907875567318275583182171449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G028082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F02AtanP5_exact : (q11EdgeS002G028082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G028082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G028082F02AtanP5 = N3.frac (19976291183441715177858548295261604664040674608115523270606353075808898011174870907875567318275583182171449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bec4e0c4edeb2793
  have hBridge2 : q11EdgeS002G028082F02AtanP4 = N3.frac (10975185969296111199934831975558143532506560698877342289554164675922458369413107708641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b2b75e4bd90de038
  have hBridge3 : q11EdgeS002G028082F02AtanDown = N3.frac (42663009317) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42663009317 : Int) * (42663009317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1820132363982428806489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F02AtanDown ^ 2) = (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) := pow_two q11EdgeS002G028082F02AtanDown
  have hBridge10 : (q11EdgeS002G028082F02AtanDown ^ 2) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10975185969296111199934831975558143532506560698877342289554164675922458369413107708641 : Int) * (1820132363982428806489 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (19976291183441715177858548295261604664040674608115523270606353075808898011174870907875567318275583182171449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F02AtanP4 * (q11EdgeS002G028082F02AtanDown ^ 2)) = N3.frac (19976291183441715177858548295261604664040674608115523270606353075808898011174870907875567318275583182171449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19976291183441715177858548295261604664040674608115523270606353075808898011174870907875567318275583182171449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (19976291183441715177858548295261604664040674608115523270606353075808898011174870907875567318275583182171449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F02AtanP4 * (q11EdgeS002G028082F02AtanDown ^ 2)) = q11EdgeS002G028082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F02AtanDown ^ 2) 4 q11EdgeS002G028082F02AtanP4 q11EdgeS002G028082F02AtanP5 q11EdgeS002G028082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_adc5bc401e76250e : q11EdgeS002G028082F02AtanP6 = N3.frac (36359494095319119424874022389882776160912198046703842118911571186859872901113588003136365863671351773586034522755124304441732561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G028082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F02AtanP6_exact : (q11EdgeS002G028082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G028082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G028082F02AtanP6 = N3.frac (36359494095319119424874022389882776160912198046703842118911571186859872901113588003136365863671351773586034522755124304441732561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_adc5bc401e76250e
  have hBridge2 : q11EdgeS002G028082F02AtanP5 = N3.frac (19976291183441715177858548295261604664040674608115523270606353075808898011174870907875567318275583182171449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bec4e0c4edeb2793
  have hBridge3 : q11EdgeS002G028082F02AtanDown = N3.frac (42663009317) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42663009317 : Int) * (42663009317 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1820132363982428806489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F02AtanDown ^ 2) = (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanDown) := pow_two q11EdgeS002G028082F02AtanDown
  have hBridge10 : (q11EdgeS002G028082F02AtanDown ^ 2) = N3.frac (1820132363982428806489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19976291183441715177858548295261604664040674608115523270606353075808898011174870907875567318275583182171449 : Int) * (1820132363982428806489 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (36359494095319119424874022389882776160912198046703842118911571186859872901113588003136365863671351773586034522755124304441732561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F02AtanP5 * (q11EdgeS002G028082F02AtanDown ^ 2)) = N3.frac (36359494095319119424874022389882776160912198046703842118911571186859872901113588003136365863671351773586034522755124304441732561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36359494095319119424874022389882776160912198046703842118911571186859872901113588003136365863671351773586034522755124304441732561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (36359494095319119424874022389882776160912198046703842118911571186859872901113588003136365863671351773586034522755124304441732561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F02AtanP5 * (q11EdgeS002G028082F02AtanDown ^ 2)) = q11EdgeS002G028082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F02AtanDown ^ 2) 5 q11EdgeS002G028082F02AtanP5 q11EdgeS002G028082F02AtanP6 q11EdgeS002G028082F02AtanP5_exact hBridge19
def q11EdgeS002G028082F02AtanSeries : QI := ⟨((5996228623895704255844840597821059418514479531946215747002591190502731578180359540742016256234429586609743922749331201926170734635160040051955242497277019119523 : Rat) / (45045 * 2 ^ 520)), ((5996228624036323430043678134859185587044150872670551267562335409637525560416316597984845332079507409868264898889113819557958770807007124915971893792506186997853 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G028082F02AtanShifted : QI := ⟨((5996228623895704255844840597821059418514479531946215747002591190502731578180359540742016256234429586609743922749331201926170734635160040051955242497277019119523 : Rat) / (45045 * 2 ^ 520)), ((5996228624036323430043678134859185587044150872670551267562335409637525560416316597984845332079507409868264898889113819557958770807007124915971893792506186997853 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G028082F02AtanPositive : QI := ⟨((4517905611011230790298265025796255015119327898985753764268399372102606515698384487206885730172616260239728383943293270944310118245926538311386500440024857515413960112200686807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4517905611013912888209563769302487933955121787925818936735430822409921998079278024223570473244848437314698109049985979316505720987900800987429477795387697374988726133184062249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G028082F02AtanValue : QI := ⟨((421116802093 : Rat) / 274877906944), ((842233604187 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_37ee0410a31eb876 : q11EdgeS002G028082F02AtanSeries.lo = N3.frac (5996228623895704255844840597821059418514479531946215747002591190502731578180359540742016256234429586609743922749331201926170734635160040051955242497277019119523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab06c12a2a57d555 : q11EdgeS002G028082F02AtanSeries.hi = N3.frac (5996228624036323430043678134859185587044150872670551267562335409637525560416316597984845332079507409868264898889113819557958770807007124915971893792506186997853) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F02AtanSeries_exact : atser q11EdgeS002G028082F02AtanRatio = q11EdgeS002G028082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G028082F02AtanRatio q11EdgeS002G028082F02AtanDown q11EdgeS002G028082F02AtanUp q11EdgeS002G028082F02AtanH0 q11EdgeS002G028082F02AtanP6 q11EdgeS002G028082F02AtanSeries
    q11EdgeS002G028082F02AtanDown_exact q11EdgeS002G028082F02AtanUp_exact q11EdgeS002G028082F02AtanH0_exact q11EdgeS002G028082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F02AtanDown = N3.frac (42663009317) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G028082F02AtanUp = N3.frac (21331504659) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G028082F02AtanH0 = N3.frac (8943009494690578293242152762924830926732565492437785080047488456716610797042169830740002661537505617867962161392799478979293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_11d6e6cecf56acb6
  have hBridge7 : q11EdgeS002G028082F02AtanP6 = N3.frac (36359494095319119424874022389882776160912198046703842118911571186859872901113588003136365863671351773586034522755124304441732561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_adc5bc401e76250e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (42663009317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42663009317 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G028082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (42663009317 : Int) * (8943009494690578293242152762924830926732565492437785080047488456716610797042169830740002661537505617867962161392799478979293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (381535697394003603756707921461799353997841185971185917912909590831350717662872887530757046553779399720040711367304461868406322909072881 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanH0) = N3.frac (381535697394003603756707921461799353997841185971185917912909590831350717662872887530757046553779399720040711367304461868406322909072881) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (42663009317 : Int) * (36359494095319119424874022389882776160912198046703842118911571186859872901113588003136365863671351773586034522755124304441732561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1551205435350006078111636098770835485890822596485475217458821383444111505553644824653106202063331632542485465345385516709890780733565270837 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanP6) = N3.frac (1551205435350006078111636098770835485890822596485475217458821383444111505553644824653106202063331632542485465345385516709890780733565270837) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1551205435350006078111636098770835485890822596485475217458821383444111505553644824653106202063331632542485465345385516709890780733565270837 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1551205435350006078111636098770835485890822596485475217458821383444111505553644824653106202063331632542485465345385516709890780733565270837 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanP6) / (13 : Rat)) = N3.frac (1551205435350006078111636098770835485890822596485475217458821383444111505553644824653106202063331632542485465345385516709890780733565270837) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((381535697394003603756707921461799353997841185971185917912909590831350717662872887530757046553779399720040711367304461868406322909072881 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1551205435350006078111636098770835485890822596485475217458821383444111505553644824653106202063331632542485465345385516709890780733565270837 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5996228623895704255844840597821059418514479531946215747002591190502731578180359540742016256234429586609743922749331201926170734635160040051955242497277019119523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanH0) - ((q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanP6) / (13 : Rat))) = N3.frac (5996228623895704255844840597821059418514479531946215747002591190502731578180359540742016256234429586609743922749331201926170734635160040051955242497277019119523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((381535697394003603756707921461799353997841185971185917912909590831350717662872887530757046553779399720040711367304461868406322909072881 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1551205435350006078111636098770835485890822596485475217458821383444111505553644824653106202063331632542485465345385516709890780733565270837 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5996228623895704266594694264796601539828117696428105664225991784147074835169991728009708989721188221455769903048219415445595009478681670851498352980884346019933 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanH0) + ((q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanP6) / (13 : Rat))) = N3.frac (5996228623895704266594694264796601539828117696428105664225991784147074835169991728009708989721188221455769903048219415445595009478681670851498352980884346019933) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21331504659 : Int) * 1099511627776 - (42663009317 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G028082F02AtanUp - q11EdgeS002G028082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5996228623895704266594694264796601539828117696428105664225991784147074835169991728009708989721188221455769903048219415445595009478681670851498352980884346019933 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5996228624036323430043678134859185587044150872670551267562335409637525560416316597984845332079507409868264898889113819557958770807007124915971893792506186997853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanH0) + ((q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G028082F02AtanUp - q11EdgeS002G028082F02AtanDown)) = N3.frac (5996228624036323430043678134859185587044150872670551267562335409637525560416316597984845332079507409868264898889113819557958770807007124915971893792506186997853) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G028082F02AtanSeries.lo = N3.frac (5996228623895704255844840597821059418514479531946215747002591190502731578180359540742016256234429586609743922749331201926170734635160040051955242497277019119523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37ee0410a31eb876
  have hBridge52 : q11EdgeS002G028082F02AtanSeries.hi = N3.frac (5996228624036323430043678134859185587044150872670551267562335409637525560416316597984845332079507409868264898889113819557958770807007124915971893792506186997853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab06c12a2a57d555
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5996228623895704255844840597821059418514479531946215747002591190502731578180359540742016256234429586609743922749331201926170734635160040051955242497277019119523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5996228623895704255844840597821059418514479531946215747002591190502731578180359540742016256234429586609743922749331201926170734635160040051955242497277019119523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanH0) - ((q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanP6) / (13 : Rat))) = q11EdgeS002G028082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5996228624036323430043678134859185587044150872670551267562335409637525560416316597984845332079507409868264898889113819557958770807007124915971893792506186997853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5996228624036323430043678134859185587044150872670551267562335409637525560416316597984845332079507409868264898889113819557958770807007124915971893792506186997853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanH0) + ((q11EdgeS002G028082F02AtanDown * q11EdgeS002G028082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G028082F02AtanUp - q11EdgeS002G028082F02AtanDown)) = q11EdgeS002G028082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a8e8df492f678c2b : q11EdgeS002G028082F02AtanShifted.lo = N3.frac (5996228623895704255844840597821059418514479531946215747002591190502731578180359540742016256234429586609743922749331201926170734635160040051955242497277019119523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be0c256216b6642c : q11EdgeS002G028082F02AtanShifted.hi = N3.frac (5996228624036323430043678134859185587044150872670551267562335409637525560416316597984845332079507409868264898889113819557958770807007124915971893792506186997853) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F02AtanShifted_exact : atanS q11EdgeS002G028082F02AtanReduced = q11EdgeS002G028082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G028082F02AtanReduced q11EdgeS002G028082F02AtanRatio q11EdgeS002G028082F02AtanIndex q11EdgeS002G028082F02AtanSeries q11EdgeS002G028082F02AtanShifted
    q11EdgeS002G028082F02AtanIndex_exact q11EdgeS002G028082F02AtanRatio_exact q11EdgeS002G028082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F02AtanSeries.lo = N3.frac (5996228623895704255844840597821059418514479531946215747002591190502731578180359540742016256234429586609743922749331201926170734635160040051955242497277019119523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37ee0410a31eb876
  have hBridge5 : q11EdgeS002G028082F02AtanSeries.hi = N3.frac (5996228624036323430043678134859185587044150872670551267562335409637525560416316597984845332079507409868264898889113819557958770807007124915971893792506186997853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab06c12a2a57d555
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5996228623895704255844840597821059418514479531946215747002591190502731578180359540742016256234429586609743922749331201926170734635160040051955242497277019119523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5996228623895704255844840597821059418514479531946215747002591190502731578180359540742016256234429586609743922749331201926170734635160040051955242497277019119523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G028082F02AtanSeries.lo) = N3.frac (5996228623895704255844840597821059418514479531946215747002591190502731578180359540742016256234429586609743922749331201926170734635160040051955242497277019119523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5996228624036323430043678134859185587044150872670551267562335409637525560416316597984845332079507409868264898889113819557958770807007124915971893792506186997853 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5996228624036323430043678134859185587044150872670551267562335409637525560416316597984845332079507409868264898889113819557958770807007124915971893792506186997853 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G028082F02AtanSeries.hi) = N3.frac (5996228624036323430043678134859185587044150872670551267562335409637525560416316597984845332079507409868264898889113819557958770807007124915971893792506186997853) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G028082F02AtanShifted.lo = N3.frac (5996228623895704255844840597821059418514479531946215747002591190502731578180359540742016256234429586609743922749331201926170734635160040051955242497277019119523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8e8df492f678c2b
  have hBridge17 : q11EdgeS002G028082F02AtanShifted.hi = N3.frac (5996228624036323430043678134859185587044150872670551267562335409637525560416316597984845332079507409868264898889113819557958770807007124915971893792506186997853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be0c256216b6642c
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5996228623895704255844840597821059418514479531946215747002591190502731578180359540742016256234429586609743922749331201926170734635160040051955242497277019119523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5996228623895704255844840597821059418514479531946215747002591190502731578180359540742016256234429586609743922749331201926170734635160040051955242497277019119523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G028082F02AtanSeries.lo) = q11EdgeS002G028082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5996228624036323430043678134859185587044150872670551267562335409637525560416316597984845332079507409868264898889113819557958770807007124915971893792506186997853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5996228624036323430043678134859185587044150872670551267562335409637525560416316597984845332079507409868264898889113819557958770807007124915971893792506186997853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G028082F02AtanSeries.hi) = q11EdgeS002G028082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G028082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f398d5ce7df8cc14 : q11EdgeS002G028082F02AtanPositive.lo = N3.frac (4517905611011230790298265025796255015119327898985753764268399372102606515698384487206885730172616260239728383943293270944310118245926538311386500440024857515413960112200686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fbf70cbc9397eef9 : q11EdgeS002G028082F02AtanPositive.hi = N3.frac (4517905611013912888209563769302487933955121787925818936735430822409921998079278024223570473244848437314698109049985979316505720987900800987429477795387697374988726133184062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F02AtanPositive_exact : atanP q11EdgeS002G028082F02AtanMagnitude = q11EdgeS002G028082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G028082F02AtanMagnitude q11EdgeS002G028082F02AtanReduced q11EdgeS002G028082F02AtanShifted q11EdgeS002G028082F02AtanPositive
    q11EdgeS002G028082F02AtanReduced_exact q11EdgeS002G028082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F02AtanMagnitude = N3.frac (384589728454470911981) (14922766393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt7 : (1 : Int) * 14922766393750000000 < (384589728454470911981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369666962060720911980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G028082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G028082F02AtanShifted.lo = N3.frac (5996228623895704255844840597821059418514479531946215747002591190502731578180359540742016256234429586609743922749331201926170734635160040051955242497277019119523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8e8df492f678c2b
  have hBridge24 : q11EdgeS002G028082F02AtanShifted.hi = N3.frac (5996228624036323430043678134859185587044150872670551267562335409637525560416316597984845332079507409868264898889113819557958770807007124915971893792506186997853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be0c256216b6642c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5996228624036323430043678134859185587044150872670551267562335409637525560416316597984845332079507409868264898889113819557958770807007124915971893792506186997853 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4517905611011230790298265025796255015119327898985753764268399372102606515698384487206885730172616260239728383943293270944310118245926538311386500440024857515413960112200686807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082F02AtanShifted.hi) = N3.frac (4517905611011230790298265025796255015119327898985753764268399372102606515698384487206885730172616260239728383943293270944310118245926538311386500440024857515413960112200686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5996228623895704255844840597821059418514479531946215747002591190502731578180359540742016256234429586609743922749331201926170734635160040051955242497277019119523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4517905611013912888209563769302487933955121787925818936735430822409921998079278024223570473244848437314698109049985979316505720987900800987429477795387697374988726133184062249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082F02AtanShifted.lo) = N3.frac (4517905611013912888209563769302487933955121787925818936735430822409921998079278024223570473244848437314698109049985979316505720987900800987429477795387697374988726133184062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G028082F02AtanPositive.lo = N3.frac (4517905611011230790298265025796255015119327898985753764268399372102606515698384487206885730172616260239728383943293270944310118245926538311386500440024857515413960112200686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f398d5ce7df8cc14
  have hBridge46 : q11EdgeS002G028082F02AtanPositive.hi = N3.frac (4517905611013912888209563769302487933955121787925818936735430822409921998079278024223570473244848437314698109049985979316505720987900800987429477795387697374988726133184062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbf70cbc9397eef9
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4517905611011230790298265025796255015119327898985753764268399372102606515698384487206885730172616260239728383943293270944310118245926538311386500440024857515413960112200686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4517905611011230790298265025796255015119327898985753764268399372102606515698384487206885730172616260239728383943293270944310118245926538311386500440024857515413960112200686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082F02AtanShifted.hi) = q11EdgeS002G028082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4517905611013912888209563769302487933955121787925818936735430822409921998079278024223570473244848437314698109049985979316505720987900800987429477795387697374988726133184062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4517905611013912888209563769302487933955121787925818936735430822409921998079278024223570473244848437314698109049985979316505720987900800987429477795387697374988726133184062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082F02AtanShifted.lo) = q11EdgeS002G028082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G028082F02AtanValue_exact : atanI q11EdgeS002G028082F02AtanArgument = q11EdgeS002G028082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G028082F02AtanArgument q11EdgeS002G028082F02AtanMagnitude q11EdgeS002G028082F02AtanPositive q11EdgeS002G028082F02AtanValue
    q11EdgeS002G028082F02AtanMagnitude_exact q11EdgeS002G028082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F02AtanArgument = N3.frac (384589728454470911981) (14922766393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt7 : (0 : Int) * 14922766393750000000 ≤ (384589728454470911981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384589728454470911981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G028082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082F02AtanPositive.lo = N3.frac (4517905611011230790298265025796255015119327898985753764268399372102606515698384487206885730172616260239728383943293270944310118245926538311386500440024857515413960112200686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f398d5ce7df8cc14
  have hBridge10 : q11EdgeS002G028082F02AtanPositive.hi = N3.frac (4517905611013912888209563769302487933955121787925818936735430822409921998079278024223570473244848437314698109049985979316505720987900800987429477795387697374988726133184062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fbf70cbc9397eef9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1684467208372 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4517905611011230790298265025796255015119327898985753764268399372102606515698384487206885730172616260239728383943293270944310118245926538311386500440024857515413960112200686807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1463351016411731158186897479347217509820205764875428831292308023068116972398808080222568313268971509830125381914002771965999296212724842753076411664075208640112748749737951232 rfl
  have hInt13 : (4517905611011230790298265025796255015119327898985753764268399372102606515698384487206885730172616260239728383943293270944310118245926538311386500440024857515413960112200686807 : Int) * 1099511627776 < ((1684467208372 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1485646582241903052507985118524766566411767054404768237553189170449689964782163226271769712907435545347108431816516096006204530209463307848667258841193629759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G028082F02AtanPositive.lo) = N3.frac (1684467208372) 1099511627776 := root129_rdn_cert (1684467208372 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1684467208374 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4517905611013912888209563769302487933955121787925818936735430822409921998079278024223570473244848437314698109049985979316505720987900800987429477795387697374988726133184062249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1463351258064788082253681072414663115312654028347159384429312302933210961790989500102570448596797292631846622326334333891365944623952482679836398261872617145878453218101428223 rfl
  have hInt17 : (4517905611013912888209563769302487933955121787925818936735430822409921998079278024223570473244848437314698109049985979316505720987900800987429477795387697374988726133184062249 : Int) * 1099511627776 ≤ (1684467208374 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1485646340588846128441201525457320960919318790933037684416184890584595975389981806391767577579609762545387191404184534080837881798235667921907272243396221254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G028082F02AtanPositive.hi) = N3.frac (1684467208374) 1099511627776 := root129_rup_cert (1684467208374 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G028082F02AtanValue.lo = N3.frac (421116802093) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G028082F02AtanValue.hi = N3.frac (842233604187) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1684467208372 : Int) * 274877906944 = (421116802093 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G028082F02AtanPositive.lo) = q11EdgeS002G028082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1684467208374 : Int) * 549755813888 = (842233604187 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G028082F02AtanPositive.hi) = q11EdgeS002G028082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G028082F02 : EV := ⟨⟨((434808928111 : Rat) / 137438953472), ((3396944751 : Rat) / 1073741824)⟩, ⟨((54552472849 : Rat) / 34359738368), ((3491358262391 : Rat) / 2199023255552)⟩, ⟨((421116802093 : Rat) / 274877906944), ((842233604187 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G028082F02AtU_exact : edge q11EdgeS002G028082F02U q11EdgeS002G028082Y = q11EdgeS002G028082F02 := by
  refine q11Edge082_exact q11EdgeS002G028082F02U q11EdgeS002G028082Y q11EdgeS002G028082F02LogArgument q11EdgeS002G028082F02AtanArgument q11EdgeS002G028082F02LogValue q11EdgeS002G028082F02AtanValue q11EdgeS002G028082F02
    q11EdgeS002G028082F02LogArgument_exact q11EdgeS002G028082F02AtanArgument_exact q11EdgeS002G028082F02LogValue_exact q11EdgeS002G028082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F02U = N3.frac (384589728454470911981) (78668547729368845000) := rfl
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
  have hInt18 : (0 : Int) * 78668547729368845000 ≤ (384589728454470911981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384589728454470911981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G028082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15733709545873769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15733709545873768 rfl
  have hInt22 : (0 : Int) * 15733709545873769 ≤ (2984553278750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2984553278750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G028082F02LogValue.lo = N3.frac (54552472849) (17179869184) := rfl
  have hBridge25 : q11EdgeS002G028082F02LogValue.hi = N3.frac (3491358262391) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (54552472849 : Int) * (34359738368 : Int) = (54552472849 : Int) * 2 * 17179869184 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F02LogValue.lo) = N3.frac (54552472849) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3491358262391 : Int) * (2199023255552 : Int) = (3491358262391 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F02LogValue.hi) = N3.frac (3491358262391) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G028082F02AtanValue.lo = N3.frac (421116802093) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G028082F02AtanValue.hi = N3.frac (842233604187) (549755813888) := rfl
  have hInt38 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((54552472849 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (20192734481 : Int) * 34359738368 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F02LogValue.lo) - (1 : Rat)) = N3.frac (20192734481) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2703030717771633983970344960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (384589728454470911981 : Int) * (20192734481 : Int) * (2703030717771633983970344960000 : Int) = (7765918270801021622970254716861 : Int) * 78668547729368845000 * 34359738368 := rfl
  have hBridge47 : (q11EdgeS002G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F02LogValue.lo) - (1 : Rat))) = N3.frac (7765918270801021622970254716861) (2703030717771633983970344960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (270303071777163398397034496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2984553278750000 : Int) * (421116802093 : Int) * (270303071777163398397034496 : Int) = (78552845776461125776484375 : Int) * 15733709545873769 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G028082Y * q11EdgeS002G028082F02AtanValue.lo) = N3.frac (78552845776461125776484375) (270303071777163398397034496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2703030717771633983970344960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (270303071777163398397034496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2703030717771633983970344960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7765918270801021622970254716861 : Int) * 270303071777163398397034496 + (78552845776461125776484375 : Int) * 2703030717771633983970344960000) * (2703030717771633983970344960000 : Int) = (8551446728565632880735098466861 : Int) * 2703030717771633983970344960000 * 270303071777163398397034496 := rfl
  have hBridge57 : ((q11EdgeS002G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F02AtanValue.lo)) = N3.frac (8551446728565632880735098466861) (2703030717771633983970344960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3491358262391 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1292335006839 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F02LogValue.hi) - (1 : Rat)) = N3.frac (1292335006839) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (384589728454470911981 : Int) * (1292335006839 : Int) * (172993965937384574974102077440000 : Int) = (497018769352417818935092202038059 : Int) * 78668547729368845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F02LogValue.hi) - (1 : Rat))) = N3.frac (497018769352417818935092202038059) (172993965937384574974102077440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (540606143554326796794068992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2984553278750000 : Int) * (842233604187 : Int) * (540606143554326796794068992 : Int) = (157105691553108786132890625 : Int) * 15733709545873769 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G028082Y * q11EdgeS002G028082F02AtanValue.hi) = N3.frac (157105691553108786132890625) (540606143554326796794068992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (540606143554326796794068992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((497018769352417818935092202038059 : Int) * 540606143554326796794068992 + (157105691553108786132890625 : Int) * 172993965937384574974102077440000) * (172993965937384574974102077440000 : Int) = (547292590649412630497617202038059 : Int) * 172993965937384574974102077440000 * 540606143554326796794068992 := rfl
  have hBridge77 : ((q11EdgeS002G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F02AtanValue.hi)) = N3.frac (547292590649412630497617202038059) (172993965937384574974102077440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2703030717771633983970344960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3478471424888 : Int) * 2703030717771633983970344960000 ≤ (8551446728565632880735098466861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1819997939346202205890738651136 rfl
  have hInt80 : (8551446728565632880735098466861 : Int) * 1099511627776 < ((3478471424888 : Int)+1) * 2703030717771633983970344960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 883032778425431778079606308863 rfl
  have hBridge81 : (rdn ((q11EdgeS002G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F02AtanValue.lo))) = N3.frac (3478471424888) 1099511627776 := root129_rdn_cert (3478471424888 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172993965937384574974102077440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3478471425024 : Int)-1) * 172993965937384574974102077440000 < (547292590649412630497617202038059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85273796985074069623416012406783 rfl
  have hInt84 : (547292590649412630497617202038059 : Int) * 1099511627776 ≤ (3478471425024 : Int) * 172993965937384574974102077440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87720168952310505350686065033216 rfl
  have hBridge85 : (rup ((q11EdgeS002G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F02AtanValue.hi))) = N3.frac (3478471425024) 1099511627776 := root129_rup_cert (3478471425024 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G028082F02.g.lo = N3.frac (434808928111) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3478471424888 : Int) * 137438953472 = (434808928111 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F02AtanValue.lo))) = q11EdgeS002G028082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G028082F02.g.hi = N3.frac (3396944751) (1073741824) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3478471425024 : Int) * 1073741824 = (3396944751 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G028082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F02AtanValue.hi))) = q11EdgeS002G028082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G028082F02.l.lo = N3.frac (54552472849) (34359738368) := rfl
  have hInt97 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (54552472849 : Int) * 34359738368 = (54552472849 : Int) * 34359738368 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F02LogValue.lo) = q11EdgeS002G028082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G028082F02.l.hi = N3.frac (3491358262391) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3491358262391 : Int) * 2199023255552 = (3491358262391 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F02LogValue.hi) = q11EdgeS002G028082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G028082F02.a.lo = N3.frac (421116802093) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (421116802093 : Int) * 274877906944 = (421116802093 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G028082F02AtanValue.lo = q11EdgeS002G028082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G028082F02.a.hi = N3.frac (842233604187) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (842233604187 : Int) * 549755813888 = (842233604187 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G028082F02AtanValue.hi = q11EdgeS002G028082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G028082F02_exact : edge (q11EdgeS002G028082X + frequencyEdge 2) q11EdgeS002G028082Y = q11EdgeS002G028082F02 := by
  rw [q11EdgeS002G028082F02U_exact]
  exact q11EdgeS002G028082F02AtU_exact

end Li2Lean.P0.Q11Data
end
