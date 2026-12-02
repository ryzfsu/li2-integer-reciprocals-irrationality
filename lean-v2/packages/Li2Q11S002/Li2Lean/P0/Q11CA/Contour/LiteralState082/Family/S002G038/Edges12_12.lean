/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G038.Coordinates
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
def q11EdgeS002G038082F03U : Rat := ((7417780976768784003309 : Rat) / 1260383001005667205000)
def q11EdgeS002G038082F03LogArgument : Rat := ((55091536488780129522563896342911812522949481 : Rat) / 1588565309224051698690396527212512025000000)
def q11EdgeS002G038082F03AtanArgument : Rat := ((7417780976768784003309 : Rat) / 260886698525000000000)
theorem q11EdgeS002G038082F03U_exact : q11EdgeS002G038082X + frequencyEdge 3 = q11EdgeS002G038082F03U := by
  have hBridge1 : q11EdgeS002G038082X = N3.frac (3006440473248948785809) (1260383001005667205000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006440473248948785809 : Int) * 2 + (7 : Int) * 1260383001005667205000) * (1260383001005667205000 : Int) = (7417780976768784003309 : Int) * 1260383001005667205000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G038082X + frequencyEdge 3) = N3.frac (7417780976768784003309) (1260383001005667205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G038082F03U = N3.frac (7417780976768784003309) (1260383001005667205000) := rfl
  have hInt9 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7417780976768784003309 : Int) * 1260383001005667205000 = (7417780976768784003309 : Int) * 1260383001005667205000 := rfl
  have hBridge12 : (q11EdgeS002G038082X + frequencyEdge 3) = q11EdgeS002G038082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G038082F03LogArgument_exact : q11EdgeS002G038082F03U ^ 2 + q11EdgeS002G038082Y ^ 2 = q11EdgeS002G038082F03LogArgument := by
  have hBridge1 : q11EdgeS002G038082F03U = N3.frac (7417780976768784003309) (1260383001005667205000) := rfl
  have hInt2 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7417780976768784003309 : Int) * (7417780976768784003309 : Int) * (1588565309224051698690396527212512025000000 : Int) = (55023474619312855285388271342911812522949481 : Int) * 1260383001005667205000 * 1260383001005667205000 := rfl
  have hBridge6 : (q11EdgeS002G038082F03U * q11EdgeS002G038082F03U) = N3.frac (55023474619312855285388271342911812522949481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F03U ^ 2) = (q11EdgeS002G038082F03U * q11EdgeS002G038082F03U) := pow_two q11EdgeS002G038082F03U
  have hBridge8 : (q11EdgeS002G038082F03U ^ 2) = N3.frac (55023474619312855285388271342911812522949481) (1588565309224051698690396527212512025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt10 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52177339705000000 : Int) * (52177339705000000 : Int) * (63542612368962067947615861088500481 : Int) = (2722474778690969487025000000000000 : Int) * 252076600201133441 * 252076600201133441 := rfl
  have hBridge14 : (q11EdgeS002G038082Y * q11EdgeS002G038082Y) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G038082Y ^ 2) = (q11EdgeS002G038082Y * q11EdgeS002G038082Y) := pow_two q11EdgeS002G038082Y
  have hBridge16 : (q11EdgeS002G038082Y ^ 2) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := hBridge15.trans hBridge14
  have hInt17 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((55023474619312855285388271342911812522949481 : Int) * 63542612368962067947615861088500481 + (2722474778690969487025000000000000 : Int) * 1588565309224051698690396527212512025000000) * (1588565309224051698690396527212512025000000 : Int) = (55091536488780129522563896342911812522949481 : Int) * 1588565309224051698690396527212512025000000 * 63542612368962067947615861088500481 := rfl
  have hBridge21 : ((q11EdgeS002G038082F03U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = N3.frac (55091536488780129522563896342911812522949481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G038082F03LogArgument = N3.frac (55091536488780129522563896342911812522949481) (1588565309224051698690396527212512025000000) := rfl
  have hInt23 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55091536488780129522563896342911812522949481 : Int) * 1588565309224051698690396527212512025000000 = (55091536488780129522563896342911812522949481 : Int) * 1588565309224051698690396527212512025000000 := rfl
  have hBridge26 : ((q11EdgeS002G038082F03U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = q11EdgeS002G038082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G038082F03AtanArgument_exact : q11EdgeS002G038082F03U / q11EdgeS002G038082Y = q11EdgeS002G038082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G038082F03U = N3.frac (7417780976768784003309) (1260383001005667205000) := rfl
  have hBridge2 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52177339705000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7417780976768784003309 : Int) * 252076600201133441 * (260886698525000000000 : Int) = (7417780976768784003309 : Int) * 1260383001005667205000 * (52177339705000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G038082F03U / q11EdgeS002G038082Y) = N3.frac (7417780976768784003309) (260886698525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G038082F03AtanArgument = N3.frac (7417780976768784003309) (260886698525000000000) := rfl
  have hInt10 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7417780976768784003309 : Int) * 260886698525000000000 = (7417780976768784003309 : Int) * 260886698525000000000 := rfl
  have hBridge13 : (q11EdgeS002G038082F03U / q11EdgeS002G038082Y) = q11EdgeS002G038082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G038082F03LogK : Int := 5
def q11EdgeS002G038082F03LogDown : Rat := ((1191597707097 : Rat) / 1099511627776)
def q11EdgeS002G038082F03LogUp : Rat := ((595798853549 : Rat) / 549755813888)
def q11EdgeS002G038082F03LogY : Rat := ((92086079321 : Rat) / 2291109334873)
theorem q11EdgeS002G038082F03LogK_exact : logRed q11EdgeS002G038082F03LogArgument = q11EdgeS002G038082F03LogK := by
  have hBridge1 : q11EdgeS002G038082F03LogArgument = N3.frac (55091536488780129522563896342911812522949481) (1588565309224051698690396527212512025000000) := rfl
  have hInt2 : (1588565309224051698690396527212512025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-647834014237584217501423702591434226711079 : Int) * 55091536488780129522563896342911812522949481 + (22466920954906125962360951914660363631427804 : Int) * 1588565309224051698690396527212512025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G038082F03LogArgument.num = (55091536488780129522563896342911812522949481 : Int) ∧ q11EdgeS002G038082F03LogArgument.den = (1588565309224051698690396527212512025000000 : Nat) := N3.canonical hInt2 (-647834014237584217501423702591434226711079) (22466920954906125962360951914660363631427804) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 55091536488780129522563896342911812522949481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (55091536488780129522563896342911812522949481 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 55091536488780129522563896342911812522949481 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1588565309224051698690396527212512025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1588565309224051698690396527212512025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1588565309224051698690396527212512025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50834089895169654358092688870800384800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55091536488780129522563896342911812522949481 : Int) * 1 * (50834089895169654358092688870800384800000000 : Int) = (55091536488780129522563896342911812522949481 : Int) * 1588565309224051698690396527212512025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G038082F03LogArgument / pow2z (5 : Int)) = N3.frac (55091536488780129522563896342911812522949481) (50834089895169654358092688870800384800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50834089895169654358092688870800384800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50834089895169654358092688870800384799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (55091536488780129522563896342911812522949481 : Int) * 3 ≤ (4 : Int) * 50834089895169654358092688870800384800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38061750114338228864679066454466101631151557 rfl
  have hBridge42 : (q11EdgeS002G038082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50834089895169654358092688870800384800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50834089895169654358092688870800384799999999 rfl
  have hInt45 : (2 : Int) * 50834089895169654358092688870800384800000000 ≤ (55091536488780129522563896342911812522949481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63606429676001079851506311287134667968848443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G038082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G038082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G038082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 55091536488780129522563896342911812522949481 : Int) - (Nat.log2 1588565309224051698690396527212512025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G038082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G038082F03LogDown_exact : rdn (q11EdgeS002G038082F03LogArgument / pow2z q11EdgeS002G038082F03LogK) = q11EdgeS002G038082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G038082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G038082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F03LogArgument = N3.frac (55091536488780129522563896342911812522949481) (1588565309224051698690396527212512025000000) := rfl
  have hInt10 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50834089895169654358092688870800384800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55091536488780129522563896342911812522949481 : Int) * 1 * (50834089895169654358092688870800384800000000 : Int) = (55091536488780129522563896342911812522949481 : Int) * 1588565309224051698690396527212512025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F03LogArgument / pow2z q11EdgeS002G038082F03LogK) = N3.frac (55091536488780129522563896342911812522949481) (50834089895169654358092688870800384800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50834089895169654358092688870800384800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1191597707097 : Int) * 50834089895169654358092688870800384800000000 ≤ (55091536488780129522563896342911812522949481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12602543001081964318751863861434285324384256 rfl
  have hInt18 : (55091536488780129522563896342911812522949481 : Int) * 1099511627776 < ((1191597707097 : Int)+1) * 50834089895169654358092688870800384800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38231546894087690039340825009366099475615743 rfl
  have hBridge19 : (rdn (q11EdgeS002G038082F03LogArgument / pow2z q11EdgeS002G038082F03LogK)) = N3.frac (1191597707097) 1099511627776 := root129_rdn_cert (1191597707097 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082F03LogDown = N3.frac (1191597707097) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1191597707097 : Int) * 1099511627776 = (1191597707097 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G038082F03LogArgument / pow2z q11EdgeS002G038082F03LogK)) = q11EdgeS002G038082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082F03LogUp_exact : rup (q11EdgeS002G038082F03LogArgument / pow2z q11EdgeS002G038082F03LogK) = q11EdgeS002G038082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G038082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G038082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F03LogArgument = N3.frac (55091536488780129522563896342911812522949481) (1588565309224051698690396527212512025000000) := rfl
  have hInt10 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50834089895169654358092688870800384800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55091536488780129522563896342911812522949481 : Int) * 1 * (50834089895169654358092688870800384800000000 : Int) = (55091536488780129522563896342911812522949481 : Int) * 1588565309224051698690396527212512025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F03LogArgument / pow2z q11EdgeS002G038082F03LogK) = N3.frac (55091536488780129522563896342911812522949481) (50834089895169654358092688870800384800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50834089895169654358092688870800384800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1191597707098 : Int)-1) * 50834089895169654358092688870800384800000000 < (55091536488780129522563896342911812522949481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12602543001081964318751863861434285324384255 rfl
  have hInt18 : (55091536488780129522563896342911812522949481 : Int) * 1099511627776 ≤ (1191597707098 : Int) * 50834089895169654358092688870800384800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38231546894087690039340825009366099475615744 rfl
  have hBridge19 : (rup (q11EdgeS002G038082F03LogArgument / pow2z q11EdgeS002G038082F03LogK)) = N3.frac (1191597707098) 1099511627776 := root129_rup_cert (1191597707098 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082F03LogUp = N3.frac (595798853549) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1191597707098 : Int) * 549755813888 = (595798853549 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G038082F03LogArgument / pow2z q11EdgeS002G038082F03LogK)) = q11EdgeS002G038082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082F03LogY_exact : logCoordinate q11EdgeS002G038082F03LogDown = q11EdgeS002G038082F03LogY := by
  have hBridge1 : q11EdgeS002G038082F03LogDown = N3.frac (1191597707097) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1191597707097 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (92086079321 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G038082F03LogDown - (1 : Rat)) = N3.frac (92086079321) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1191597707097 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2291109334873 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G038082F03LogDown + (1 : Rat)) = N3.frac (2291109334873) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92086079321 : Int) * 1099511627776 * (2291109334873 : Int) = (92086079321 : Int) * 1099511627776 * (2291109334873 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G038082F03LogDown - (1 : Rat)) / (q11EdgeS002G038082F03LogDown + (1 : Rat))) = N3.frac (92086079321) (2291109334873) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G038082F03LogDown = ((q11EdgeS002G038082F03LogDown - (1 : Rat)) / (q11EdgeS002G038082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G038082F03LogDown = N3.frac (92086079321) (2291109334873) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G038082F03LogY = N3.frac (92086079321) (2291109334873) := rfl
  have hInt23 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92086079321 : Int) * 2291109334873 = (92086079321 : Int) * 2291109334873 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G038082F03LogDown = q11EdgeS002G038082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G038082F03LogH0 : Rat := ((13816416375718554141999918525959154100690584649695949963177174112736952466509157878954787613377847852178219299998504919861185452 : Rat) / 13808973209775996277740211039489508062044338818809680690728158876666469741636609406259753545735166510305492937977381252937913785)
def q11EdgeS002G038082F03LogH1 : Rat := ((877747772591695271315812112242966092939256329681539618567643074612948580556165536313622227379573457187 : Rat) / 2630690505866784745958893273200143897808979630358093922357315262807115979124975644881615295472231822665)
def q11EdgeS002G038082F03LogH2 : Rat := ((100348202348725557945554020057098144418303796098610594976280303053235149235552 : Rat) / 501161993185581825009986852082091950860389461066564380836968413504126791847385)
def q11EdgeS002G038082F03LogH3 : Rat := ((2731269212785791256182300593395560259483104066713615 : Rat) / 19094860672786705771813753658745074670415698124776213)
def q11EdgeS002G038082F03LogH4 : Rat := ((57817320441806626527576788 : Rat) / 519669016449877844938686771)
def q11EdgeS002G038082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082F03LogP1 : Rat := ((8479846004713503821041 : Rat) / 5249181984342200453926129)
def q11EdgeS002G038082F03LogP2 : Rat := ((71907788263655573067895597642968107354323681 : Rat) / 27553911504742721171448417977987120736530588924641)
def q11EdgeS002G038082F03LogP3 : Rat := ((609766971015344291400849930492613003691124736332230563665812371921 : Rat) / 144635495868854783552665758176649913668222066685877166186715270852561844689)
def q11EdgeS002G038082F03LogP4 : Rat := ((5170730012970722175883753692648135114870119983210520698020206780266216001229004917389761 : Rat) / 759218039211193288877025475671037199944871466192812098804419989266122937698405669518503692776978881)
def q11EdgeS002G038082F03LogP5 : Rat := ((43846994241941982233988023683276824652622005833010959098324778461642813835771517429703065487000817021389761201 : Rat) / 3985273653615006140761965667962339989045985229093702941047087698893642061078386553033117906417075471949637211537483767081649)
def q11EdgeS002G038082F03LogP6 : Rat := ((371815758941227725179510665162676535394195421446929821439431925222829975634974979859225890312822060498573283506664557649068029230241 : Rat) / 20919426665229509159423975909209779499867841845384623280934530024809590355138424501578850445053817088878676293127051067592473520471101079510557506721)
theorem q11EdgeS002G038082F03LogH6_exact : hsum (q11EdgeS002G038082F03LogY ^ 2) 6 0 = q11EdgeS002G038082F03LogH6 := by
  have hBridge1 : q11EdgeS002G038082F03LogY = N3.frac (92086079321) (2291109334873) := rfl
  have hInt2 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92086079321 : Int) * (92086079321 : Int) * (5249181984342200453926129 : Int) = (8479846004713503821041 : Int) * 2291109334873 * 2291109334873 := rfl
  have hBridge6 : (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) = N3.frac (8479846004713503821041) (5249181984342200453926129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F03LogY ^ 2) = (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) := pow_two q11EdgeS002G038082F03LogY
  have hBridge8 : (q11EdgeS002G038082F03LogY ^ 2) = N3.frac (8479846004713503821041) (5249181984342200453926129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G038082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G038082F03LogH5_exact : hsum (q11EdgeS002G038082F03LogY ^ 2) 5 1 = q11EdgeS002G038082F03LogH5 := by
  have hBridge1 : q11EdgeS002G038082F03LogY = N3.frac (92086079321) (2291109334873) := rfl
  have hInt2 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92086079321 : Int) * (92086079321 : Int) * (5249181984342200453926129 : Int) = (8479846004713503821041 : Int) * 2291109334873 * 2291109334873 := rfl
  have hBridge6 : (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) = N3.frac (8479846004713503821041) (5249181984342200453926129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F03LogY ^ 2) = (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) := pow_two q11EdgeS002G038082F03LogY
  have hBridge8 : (q11EdgeS002G038082F03LogY ^ 2) = N3.frac (8479846004713503821041) (5249181984342200453926129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8479846004713503821041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5249181984342200453926129 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G038082F03LogY ^ 2) * q11EdgeS002G038082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082F03LogY ^ 2) * q11EdgeS002G038082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082F03LogY ^ 2) * q11EdgeS002G038082F03LogH6)) = q11EdgeS002G038082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F03LogY ^ 2) 5 0 q11EdgeS002G038082F03LogH6 q11EdgeS002G038082F03LogH5 q11EdgeS002G038082F03LogH6_exact hBridge32
theorem q11EdgeS002G038082F03LogH4_exact : hsum (q11EdgeS002G038082F03LogY ^ 2) 4 2 = q11EdgeS002G038082F03LogH4 := by
  have hBridge1 : q11EdgeS002G038082F03LogY = N3.frac (92086079321) (2291109334873) := rfl
  have hInt2 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92086079321 : Int) * (92086079321 : Int) * (5249181984342200453926129 : Int) = (8479846004713503821041 : Int) * 2291109334873 * 2291109334873 := rfl
  have hBridge6 : (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) = N3.frac (8479846004713503821041) (5249181984342200453926129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F03LogY ^ 2) = (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) := pow_two q11EdgeS002G038082F03LogY
  have hBridge8 : (q11EdgeS002G038082F03LogY ^ 2) = N3.frac (8479846004713503821041) (5249181984342200453926129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F03LogH4 = N3.frac (57817320441806626527576788) (519669016449877844938686771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57741001827764204993187419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8479846004713503821041 : Int) * (1 : Int) * (57741001827764204993187419 : Int) = (8479846004713503821041 : Int) * 5249181984342200453926129 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G038082F03LogY ^ 2) * q11EdgeS002G038082F03LogH5) = N3.frac (8479846004713503821041) (57741001827764204993187419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57741001827764204993187419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (519669016449877844938686771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57741001827764204993187419 + (8479846004713503821041 : Int) * 9) * (519669016449877844938686771 : Int) = (57817320441806626527576788 : Int) * 9 * 57741001827764204993187419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082F03LogY ^ 2) * q11EdgeS002G038082F03LogH5)) = N3.frac (57817320441806626527576788) (519669016449877844938686771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (519669016449877844938686771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (519669016449877844938686771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57817320441806626527576788 : Int) * 519669016449877844938686771 = (57817320441806626527576788 : Int) * 519669016449877844938686771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082F03LogY ^ 2) * q11EdgeS002G038082F03LogH5)) = q11EdgeS002G038082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F03LogY ^ 2) 4 1 q11EdgeS002G038082F03LogH5 q11EdgeS002G038082F03LogH4 q11EdgeS002G038082F03LogH5_exact hBridge32
theorem q11EdgeS002G038082F03LogH3_exact : hsum (q11EdgeS002G038082F03LogY ^ 2) 3 3 = q11EdgeS002G038082F03LogH3 := by
  have hBridge1 : q11EdgeS002G038082F03LogY = N3.frac (92086079321) (2291109334873) := rfl
  have hInt2 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92086079321 : Int) * (92086079321 : Int) * (5249181984342200453926129 : Int) = (8479846004713503821041 : Int) * 2291109334873 * 2291109334873 := rfl
  have hBridge6 : (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) = N3.frac (8479846004713503821041) (5249181984342200453926129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F03LogY ^ 2) = (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) := pow_two q11EdgeS002G038082F03LogY
  have hBridge8 : (q11EdgeS002G038082F03LogY ^ 2) = N3.frac (8479846004713503821041) (5249181984342200453926129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F03LogH3 = N3.frac (2731269212785791256182300593395560259483104066713615) (19094860672786705771813753658745074670415698124776213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F03LogH4 = N3.frac (57817320441806626527576788) (519669016449877844938686771) := rfl
  have hInt19 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (519669016449877844938686771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2727837238969529395973393379820724952916528303539459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8479846004713503821041 : Int) * (57817320441806626527576788 : Int) * (2727837238969529395973393379820724952916528303539459 : Int) = (490281973751694315558173367833615223796537596308 : Int) * 5249181984342200453926129 * 519669016449877844938686771 := rfl
  have hBridge23 : ((q11EdgeS002G038082F03LogY ^ 2) * q11EdgeS002G038082F03LogH4) = N3.frac (490281973751694315558173367833615223796537596308) (2727837238969529395973393379820724952916528303539459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2727837238969529395973393379820724952916528303539459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19094860672786705771813753658745074670415698124776213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2727837238969529395973393379820724952916528303539459 + (490281973751694315558173367833615223796537596308 : Int) * 7) * (19094860672786705771813753658745074670415698124776213 : Int) = (2731269212785791256182300593395560259483104066713615 : Int) * 7 * 2727837238969529395973393379820724952916528303539459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082F03LogY ^ 2) * q11EdgeS002G038082F03LogH4)) = N3.frac (2731269212785791256182300593395560259483104066713615) (19094860672786705771813753658745074670415698124776213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19094860672786705771813753658745074670415698124776213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19094860672786705771813753658745074670415698124776213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2731269212785791256182300593395560259483104066713615 : Int) * 19094860672786705771813753658745074670415698124776213 = (2731269212785791256182300593395560259483104066713615 : Int) * 19094860672786705771813753658745074670415698124776213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082F03LogY ^ 2) * q11EdgeS002G038082F03LogH4)) = q11EdgeS002G038082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F03LogY ^ 2) 3 2 q11EdgeS002G038082F03LogH4 q11EdgeS002G038082F03LogH3 q11EdgeS002G038082F03LogH4_exact hBridge32
theorem q11EdgeS002G038082F03LogH2_exact : hsum (q11EdgeS002G038082F03LogY ^ 2) 2 4 = q11EdgeS002G038082F03LogH2 := by
  have hBridge1 : q11EdgeS002G038082F03LogY = N3.frac (92086079321) (2291109334873) := rfl
  have hInt2 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92086079321 : Int) * (92086079321 : Int) * (5249181984342200453926129 : Int) = (8479846004713503821041 : Int) * 2291109334873 * 2291109334873 := rfl
  have hBridge6 : (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) = N3.frac (8479846004713503821041) (5249181984342200453926129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F03LogY ^ 2) = (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) := pow_two q11EdgeS002G038082F03LogY
  have hBridge8 : (q11EdgeS002G038082F03LogY ^ 2) = N3.frac (8479846004713503821041) (5249181984342200453926129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F03LogH2 = N3.frac (100348202348725557945554020057098144418303796098610594976280303053235149235552) (501161993185581825009986852082091950860389461066564380836968413504126791847385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F03LogH3 = N3.frac (2731269212785791256182300593395560259483104066713615) (19094860672786705771813753658745074670415698124776213) := rfl
  have hInt19 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19094860672786705771813753658745074670415698124776213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100232398637116365001997370416418390172077892213312876167393682700825358369477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8479846004713503821041 : Int) * (2731269212785791256182300593395560259483104066713615 : Int) * (100232398637116365001997370416418390172077892213312876167393682700825358369477 : Int) = (23160742321838588711329928135950849245180777059543761777324070481958173215 : Int) * 5249181984342200453926129 * 19094860672786705771813753658745074670415698124776213 := rfl
  have hBridge23 : ((q11EdgeS002G038082F03LogY ^ 2) * q11EdgeS002G038082F03LogH3) = N3.frac (23160742321838588711329928135950849245180777059543761777324070481958173215) (100232398637116365001997370416418390172077892213312876167393682700825358369477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100232398637116365001997370416418390172077892213312876167393682700825358369477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (501161993185581825009986852082091950860389461066564380836968413504126791847385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 100232398637116365001997370416418390172077892213312876167393682700825358369477 + (23160742321838588711329928135950849245180777059543761777324070481958173215 : Int) * 5) * (501161993185581825009986852082091950860389461066564380836968413504126791847385 : Int) = (100348202348725557945554020057098144418303796098610594976280303053235149235552 : Int) * 5 * 100232398637116365001997370416418390172077892213312876167393682700825358369477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082F03LogY ^ 2) * q11EdgeS002G038082F03LogH3)) = N3.frac (100348202348725557945554020057098144418303796098610594976280303053235149235552) (501161993185581825009986852082091950860389461066564380836968413504126791847385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (501161993185581825009986852082091950860389461066564380836968413504126791847385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (501161993185581825009986852082091950860389461066564380836968413504126791847385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100348202348725557945554020057098144418303796098610594976280303053235149235552 : Int) * 501161993185581825009986852082091950860389461066564380836968413504126791847385 = (100348202348725557945554020057098144418303796098610594976280303053235149235552 : Int) * 501161993185581825009986852082091950860389461066564380836968413504126791847385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082F03LogY ^ 2) * q11EdgeS002G038082F03LogH3)) = q11EdgeS002G038082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F03LogY ^ 2) 2 3 q11EdgeS002G038082F03LogH3 q11EdgeS002G038082F03LogH2 q11EdgeS002G038082F03LogH3_exact hBridge32
theorem q11EdgeS002G038082F03LogH1_exact : hsum (q11EdgeS002G038082F03LogY ^ 2) 1 5 = q11EdgeS002G038082F03LogH1 := by
  have hBridge1 : q11EdgeS002G038082F03LogY = N3.frac (92086079321) (2291109334873) := rfl
  have hInt2 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92086079321 : Int) * (92086079321 : Int) * (5249181984342200453926129 : Int) = (8479846004713503821041 : Int) * 2291109334873 * 2291109334873 := rfl
  have hBridge6 : (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) = N3.frac (8479846004713503821041) (5249181984342200453926129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F03LogY ^ 2) = (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) := pow_two q11EdgeS002G038082F03LogY
  have hBridge8 : (q11EdgeS002G038082F03LogY ^ 2) = N3.frac (8479846004713503821041) (5249181984342200453926129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F03LogH1 = N3.frac (877747772591695271315812112242966092939256329681539618567643074612948580556165536313622227379573457187) (2630690505866784745958893273200143897808979630358093922357315262807115979124975644881615295472231822665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F03LogH2 = N3.frac (100348202348725557945554020057098144418303796098610594976280303053235149235552) (501161993185581825009986852082091950860389461066564380836968413504126791847385) := rfl
  have hInt19 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (501161993185581825009986852082091950860389461066564380836968413504126791847385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2630690505866784745958893273200143897808979630358093922357315262807115979124975644881615295472231822665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8479846004713503821041 : Int) * (100348202348725557945554020057098144418303796098610594976280303053235149235552 : Int) * (2630690505866784745958893273200143897808979630358093922357315262807115979124975644881615295472231822665 : Int) = (850937302767022662847687842918127002929786228841644448537987010576587514506988019750462222162849632 : Int) * 5249181984342200453926129 * 501161993185581825009986852082091950860389461066564380836968413504126791847385 := rfl
  have hBridge23 : ((q11EdgeS002G038082F03LogY ^ 2) * q11EdgeS002G038082F03LogH2) = N3.frac (850937302767022662847687842918127002929786228841644448537987010576587514506988019750462222162849632) (2630690505866784745958893273200143897808979630358093922357315262807115979124975644881615295472231822665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2630690505866784745958893273200143897808979630358093922357315262807115979124975644881615295472231822665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2630690505866784745958893273200143897808979630358093922357315262807115979124975644881615295472231822665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2630690505866784745958893273200143897808979630358093922357315262807115979124975644881615295472231822665 + (850937302767022662847687842918127002929786228841644448537987010576587514506988019750462222162849632 : Int) * 3) * (2630690505866784745958893273200143897808979630358093922357315262807115979124975644881615295472231822665 : Int) = (877747772591695271315812112242966092939256329681539618567643074612948580556165536313622227379573457187 : Int) * 3 * 2630690505866784745958893273200143897808979630358093922357315262807115979124975644881615295472231822665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082F03LogY ^ 2) * q11EdgeS002G038082F03LogH2)) = N3.frac (877747772591695271315812112242966092939256329681539618567643074612948580556165536313622227379573457187) (2630690505866784745958893273200143897808979630358093922357315262807115979124975644881615295472231822665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2630690505866784745958893273200143897808979630358093922357315262807115979124975644881615295472231822665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2630690505866784745958893273200143897808979630358093922357315262807115979124975644881615295472231822665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (877747772591695271315812112242966092939256329681539618567643074612948580556165536313622227379573457187 : Int) * 2630690505866784745958893273200143897808979630358093922357315262807115979124975644881615295472231822665 = (877747772591695271315812112242966092939256329681539618567643074612948580556165536313622227379573457187 : Int) * 2630690505866784745958893273200143897808979630358093922357315262807115979124975644881615295472231822665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082F03LogY ^ 2) * q11EdgeS002G038082F03LogH2)) = q11EdgeS002G038082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F03LogY ^ 2) 1 4 q11EdgeS002G038082F03LogH2 q11EdgeS002G038082F03LogH1 q11EdgeS002G038082F03LogH2_exact hBridge32
theorem q11EdgeS002G038082F03LogH0_exact : hsum (q11EdgeS002G038082F03LogY ^ 2) 0 6 = q11EdgeS002G038082F03LogH0 := by
  have hBridge1 : q11EdgeS002G038082F03LogY = N3.frac (92086079321) (2291109334873) := rfl
  have hInt2 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92086079321 : Int) * (92086079321 : Int) * (5249181984342200453926129 : Int) = (8479846004713503821041 : Int) * 2291109334873 * 2291109334873 := rfl
  have hBridge6 : (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) = N3.frac (8479846004713503821041) (5249181984342200453926129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F03LogY ^ 2) = (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) := pow_two q11EdgeS002G038082F03LogY
  have hBridge8 : (q11EdgeS002G038082F03LogY ^ 2) = N3.frac (8479846004713503821041) (5249181984342200453926129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F03LogH0 = N3.frac (13816416375718554141999918525959154100690584649695949963177174112736952466509157878954787613377847852178219299998504919861185452) (13808973209775996277740211039489508062044338818809680690728158876666469741636609406259753545735166510305492937977381252937913785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F03LogH1 = N3.frac (877747772591695271315812112242966092939256329681539618567643074612948580556165536313622227379573457187) (2630690505866784745958893273200143897808979630358093922357315262807115979124975644881615295472231822665) := rfl
  have hInt19 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2630690505866784745958893273200143897808979630358093922357315262807115979124975644881615295472231822665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13808973209775996277740211039489508062044338818809680690728158876666469741636609406259753545735166510305492937977381252937913785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8479846004713503821041 : Int) * (877747772591695271315812112242966092939256329681539618567643074612948580556165536313622227379573457187 : Int) * (13808973209775996277740211039489508062044338818809680690728158876666469741636609406259753545735166510305492937977381252937913785 : Int) = (7443165942557864259707486469646038646245830886269272449015236070482724872548472695034067642681341872726362021123666923271667 : Int) * 5249181984342200453926129 * 2630690505866784745958893273200143897808979630358093922357315262807115979124975644881615295472231822665 := rfl
  have hBridge23 : ((q11EdgeS002G038082F03LogY ^ 2) * q11EdgeS002G038082F03LogH1) = N3.frac (7443165942557864259707486469646038646245830886269272449015236070482724872548472695034067642681341872726362021123666923271667) (13808973209775996277740211039489508062044338818809680690728158876666469741636609406259753545735166510305492937977381252937913785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13808973209775996277740211039489508062044338818809680690728158876666469741636609406259753545735166510305492937977381252937913785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13808973209775996277740211039489508062044338818809680690728158876666469741636609406259753545735166510305492937977381252937913785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13808973209775996277740211039489508062044338818809680690728158876666469741636609406259753545735166510305492937977381252937913785 + (7443165942557864259707486469646038646245830886269272449015236070482724872548472695034067642681341872726362021123666923271667 : Int) * 1) * (13808973209775996277740211039489508062044338818809680690728158876666469741636609406259753545735166510305492937977381252937913785 : Int) = (13816416375718554141999918525959154100690584649695949963177174112736952466509157878954787613377847852178219299998504919861185452 : Int) * 1 * 13808973209775996277740211039489508062044338818809680690728158876666469741636609406259753545735166510305492937977381252937913785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082F03LogY ^ 2) * q11EdgeS002G038082F03LogH1)) = N3.frac (13816416375718554141999918525959154100690584649695949963177174112736952466509157878954787613377847852178219299998504919861185452) (13808973209775996277740211039489508062044338818809680690728158876666469741636609406259753545735166510305492937977381252937913785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13808973209775996277740211039489508062044338818809680690728158876666469741636609406259753545735166510305492937977381252937913785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13808973209775996277740211039489508062044338818809680690728158876666469741636609406259753545735166510305492937977381252937913785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13816416375718554141999918525959154100690584649695949963177174112736952466509157878954787613377847852178219299998504919861185452 : Int) * 13808973209775996277740211039489508062044338818809680690728158876666469741636609406259753545735166510305492937977381252937913785 = (13816416375718554141999918525959154100690584649695949963177174112736952466509157878954787613377847852178219299998504919861185452 : Int) * 13808973209775996277740211039489508062044338818809680690728158876666469741636609406259753545735166510305492937977381252937913785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082F03LogY ^ 2) * q11EdgeS002G038082F03LogH1)) = q11EdgeS002G038082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F03LogY ^ 2) 0 5 q11EdgeS002G038082F03LogH1 q11EdgeS002G038082F03LogH0 q11EdgeS002G038082F03LogH1_exact hBridge32
theorem q11EdgeS002G038082F03LogP0_exact : (q11EdgeS002G038082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G038082F03LogP0 := by
  have hBridge1 : q11EdgeS002G038082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G038082F03LogP1_exact : (q11EdgeS002G038082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G038082F03LogP1 := by
  have hBridge1 : q11EdgeS002G038082F03LogP1 = N3.frac (8479846004713503821041) (5249181984342200453926129) := rfl
  have hBridge2 : q11EdgeS002G038082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082F03LogY = N3.frac (92086079321) (2291109334873) := rfl
  have hInt4 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92086079321 : Int) * (92086079321 : Int) * (5249181984342200453926129 : Int) = (8479846004713503821041 : Int) * 2291109334873 * 2291109334873 := rfl
  have hBridge8 : (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) = N3.frac (8479846004713503821041) (5249181984342200453926129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F03LogY ^ 2) = (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) := pow_two q11EdgeS002G038082F03LogY
  have hBridge10 : (q11EdgeS002G038082F03LogY ^ 2) = N3.frac (8479846004713503821041) (5249181984342200453926129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8479846004713503821041 : Int) * (5249181984342200453926129 : Int) = (8479846004713503821041 : Int) * 1 * 5249181984342200453926129 := rfl
  have hBridge15 : (q11EdgeS002G038082F03LogP0 * (q11EdgeS002G038082F03LogY ^ 2)) = N3.frac (8479846004713503821041) (5249181984342200453926129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8479846004713503821041 : Int) * 5249181984342200453926129 = (8479846004713503821041 : Int) * 5249181984342200453926129 := rfl
  have hBridge19 : (q11EdgeS002G038082F03LogP0 * (q11EdgeS002G038082F03LogY ^ 2)) = q11EdgeS002G038082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F03LogY ^ 2) 0 q11EdgeS002G038082F03LogP0 q11EdgeS002G038082F03LogP1 q11EdgeS002G038082F03LogP0_exact hBridge19
theorem q11EdgeS002G038082F03LogP2_exact : (q11EdgeS002G038082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G038082F03LogP2 := by
  have hBridge1 : q11EdgeS002G038082F03LogP2 = N3.frac (71907788263655573067895597642968107354323681) (27553911504742721171448417977987120736530588924641) := rfl
  have hBridge2 : q11EdgeS002G038082F03LogP1 = N3.frac (8479846004713503821041) (5249181984342200453926129) := rfl
  have hBridge3 : q11EdgeS002G038082F03LogY = N3.frac (92086079321) (2291109334873) := rfl
  have hInt4 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92086079321 : Int) * (92086079321 : Int) * (5249181984342200453926129 : Int) = (8479846004713503821041 : Int) * 2291109334873 * 2291109334873 := rfl
  have hBridge8 : (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) = N3.frac (8479846004713503821041) (5249181984342200453926129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F03LogY ^ 2) = (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) := pow_two q11EdgeS002G038082F03LogY
  have hBridge10 : (q11EdgeS002G038082F03LogY ^ 2) = N3.frac (8479846004713503821041) (5249181984342200453926129) := hBridge9.trans hBridge8
  have hInt11 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27553911504742721171448417977987120736530588924641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8479846004713503821041 : Int) * (8479846004713503821041 : Int) * (27553911504742721171448417977987120736530588924641 : Int) = (71907788263655573067895597642968107354323681 : Int) * 5249181984342200453926129 * 5249181984342200453926129 := rfl
  have hBridge15 : (q11EdgeS002G038082F03LogP1 * (q11EdgeS002G038082F03LogY ^ 2)) = N3.frac (71907788263655573067895597642968107354323681) (27553911504742721171448417977987120736530588924641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27553911504742721171448417977987120736530588924641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27553911504742721171448417977987120736530588924641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71907788263655573067895597642968107354323681 : Int) * 27553911504742721171448417977987120736530588924641 = (71907788263655573067895597642968107354323681 : Int) * 27553911504742721171448417977987120736530588924641 := rfl
  have hBridge19 : (q11EdgeS002G038082F03LogP1 * (q11EdgeS002G038082F03LogY ^ 2)) = q11EdgeS002G038082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F03LogY ^ 2) 1 q11EdgeS002G038082F03LogP1 q11EdgeS002G038082F03LogP2 q11EdgeS002G038082F03LogP1_exact hBridge19
theorem q11EdgeS002G038082F03LogP3_exact : (q11EdgeS002G038082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G038082F03LogP3 := by
  have hBridge1 : q11EdgeS002G038082F03LogP3 = N3.frac (609766971015344291400849930492613003691124736332230563665812371921) (144635495868854783552665758176649913668222066685877166186715270852561844689) := rfl
  have hBridge2 : q11EdgeS002G038082F03LogP2 = N3.frac (71907788263655573067895597642968107354323681) (27553911504742721171448417977987120736530588924641) := rfl
  have hBridge3 : q11EdgeS002G038082F03LogY = N3.frac (92086079321) (2291109334873) := rfl
  have hInt4 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92086079321 : Int) * (92086079321 : Int) * (5249181984342200453926129 : Int) = (8479846004713503821041 : Int) * 2291109334873 * 2291109334873 := rfl
  have hBridge8 : (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) = N3.frac (8479846004713503821041) (5249181984342200453926129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F03LogY ^ 2) = (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) := pow_two q11EdgeS002G038082F03LogY
  have hBridge10 : (q11EdgeS002G038082F03LogY ^ 2) = N3.frac (8479846004713503821041) (5249181984342200453926129) := hBridge9.trans hBridge8
  have hInt11 : (27553911504742721171448417977987120736530588924641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (144635495868854783552665758176649913668222066685877166186715270852561844689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71907788263655573067895597642968107354323681 : Int) * (8479846004713503821041 : Int) * (144635495868854783552665758176649913668222066685877166186715270852561844689 : Int) = (609766971015344291400849930492613003691124736332230563665812371921 : Int) * 27553911504742721171448417977987120736530588924641 * 5249181984342200453926129 := rfl
  have hBridge15 : (q11EdgeS002G038082F03LogP2 * (q11EdgeS002G038082F03LogY ^ 2)) = N3.frac (609766971015344291400849930492613003691124736332230563665812371921) (144635495868854783552665758176649913668222066685877166186715270852561844689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (144635495868854783552665758176649913668222066685877166186715270852561844689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (144635495868854783552665758176649913668222066685877166186715270852561844689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (609766971015344291400849930492613003691124736332230563665812371921 : Int) * 144635495868854783552665758176649913668222066685877166186715270852561844689 = (609766971015344291400849930492613003691124736332230563665812371921 : Int) * 144635495868854783552665758176649913668222066685877166186715270852561844689 := rfl
  have hBridge19 : (q11EdgeS002G038082F03LogP2 * (q11EdgeS002G038082F03LogY ^ 2)) = q11EdgeS002G038082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F03LogY ^ 2) 2 q11EdgeS002G038082F03LogP2 q11EdgeS002G038082F03LogP3 q11EdgeS002G038082F03LogP2_exact hBridge19
theorem q11EdgeS002G038082F03LogP4_exact : (q11EdgeS002G038082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G038082F03LogP4 := by
  have hBridge1 : q11EdgeS002G038082F03LogP4 = N3.frac (5170730012970722175883753692648135114870119983210520698020206780266216001229004917389761) (759218039211193288877025475671037199944871466192812098804419989266122937698405669518503692776978881) := rfl
  have hBridge2 : q11EdgeS002G038082F03LogP3 = N3.frac (609766971015344291400849930492613003691124736332230563665812371921) (144635495868854783552665758176649913668222066685877166186715270852561844689) := rfl
  have hBridge3 : q11EdgeS002G038082F03LogY = N3.frac (92086079321) (2291109334873) := rfl
  have hInt4 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92086079321 : Int) * (92086079321 : Int) * (5249181984342200453926129 : Int) = (8479846004713503821041 : Int) * 2291109334873 * 2291109334873 := rfl
  have hBridge8 : (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) = N3.frac (8479846004713503821041) (5249181984342200453926129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F03LogY ^ 2) = (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) := pow_two q11EdgeS002G038082F03LogY
  have hBridge10 : (q11EdgeS002G038082F03LogY ^ 2) = N3.frac (8479846004713503821041) (5249181984342200453926129) := hBridge9.trans hBridge8
  have hInt11 : (144635495868854783552665758176649913668222066685877166186715270852561844689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (759218039211193288877025475671037199944871466192812098804419989266122937698405669518503692776978881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (609766971015344291400849930492613003691124736332230563665812371921 : Int) * (8479846004713503821041 : Int) * (759218039211193288877025475671037199944871466192812098804419989266122937698405669518503692776978881 : Int) = (5170730012970722175883753692648135114870119983210520698020206780266216001229004917389761 : Int) * 144635495868854783552665758176649913668222066685877166186715270852561844689 * 5249181984342200453926129 := rfl
  have hBridge15 : (q11EdgeS002G038082F03LogP3 * (q11EdgeS002G038082F03LogY ^ 2)) = N3.frac (5170730012970722175883753692648135114870119983210520698020206780266216001229004917389761) (759218039211193288877025475671037199944871466192812098804419989266122937698405669518503692776978881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (759218039211193288877025475671037199944871466192812098804419989266122937698405669518503692776978881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (759218039211193288877025475671037199944871466192812098804419989266122937698405669518503692776978881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5170730012970722175883753692648135114870119983210520698020206780266216001229004917389761 : Int) * 759218039211193288877025475671037199944871466192812098804419989266122937698405669518503692776978881 = (5170730012970722175883753692648135114870119983210520698020206780266216001229004917389761 : Int) * 759218039211193288877025475671037199944871466192812098804419989266122937698405669518503692776978881 := rfl
  have hBridge19 : (q11EdgeS002G038082F03LogP3 * (q11EdgeS002G038082F03LogY ^ 2)) = q11EdgeS002G038082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F03LogY ^ 2) 3 q11EdgeS002G038082F03LogP3 q11EdgeS002G038082F03LogP4 q11EdgeS002G038082F03LogP3_exact hBridge19
theorem q11EdgeS002G038082F03LogP5_exact : (q11EdgeS002G038082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G038082F03LogP5 := by
  have hBridge1 : q11EdgeS002G038082F03LogP5 = N3.frac (43846994241941982233988023683276824652622005833010959098324778461642813835771517429703065487000817021389761201) (3985273653615006140761965667962339989045985229093702941047087698893642061078386553033117906417075471949637211537483767081649) := rfl
  have hBridge2 : q11EdgeS002G038082F03LogP4 = N3.frac (5170730012970722175883753692648135114870119983210520698020206780266216001229004917389761) (759218039211193288877025475671037199944871466192812098804419989266122937698405669518503692776978881) := rfl
  have hBridge3 : q11EdgeS002G038082F03LogY = N3.frac (92086079321) (2291109334873) := rfl
  have hInt4 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92086079321 : Int) * (92086079321 : Int) * (5249181984342200453926129 : Int) = (8479846004713503821041 : Int) * 2291109334873 * 2291109334873 := rfl
  have hBridge8 : (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) = N3.frac (8479846004713503821041) (5249181984342200453926129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F03LogY ^ 2) = (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) := pow_two q11EdgeS002G038082F03LogY
  have hBridge10 : (q11EdgeS002G038082F03LogY ^ 2) = N3.frac (8479846004713503821041) (5249181984342200453926129) := hBridge9.trans hBridge8
  have hInt11 : (759218039211193288877025475671037199944871466192812098804419989266122937698405669518503692776978881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3985273653615006140761965667962339989045985229093702941047087698893642061078386553033117906417075471949637211537483767081649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5170730012970722175883753692648135114870119983210520698020206780266216001229004917389761 : Int) * (8479846004713503821041 : Int) * (3985273653615006140761965667962339989045985229093702941047087698893642061078386553033117906417075471949637211537483767081649 : Int) = (43846994241941982233988023683276824652622005833010959098324778461642813835771517429703065487000817021389761201 : Int) * 759218039211193288877025475671037199944871466192812098804419989266122937698405669518503692776978881 * 5249181984342200453926129 := rfl
  have hBridge15 : (q11EdgeS002G038082F03LogP4 * (q11EdgeS002G038082F03LogY ^ 2)) = N3.frac (43846994241941982233988023683276824652622005833010959098324778461642813835771517429703065487000817021389761201) (3985273653615006140761965667962339989045985229093702941047087698893642061078386553033117906417075471949637211537483767081649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3985273653615006140761965667962339989045985229093702941047087698893642061078386553033117906417075471949637211537483767081649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3985273653615006140761965667962339989045985229093702941047087698893642061078386553033117906417075471949637211537483767081649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43846994241941982233988023683276824652622005833010959098324778461642813835771517429703065487000817021389761201 : Int) * 3985273653615006140761965667962339989045985229093702941047087698893642061078386553033117906417075471949637211537483767081649 = (43846994241941982233988023683276824652622005833010959098324778461642813835771517429703065487000817021389761201 : Int) * 3985273653615006140761965667962339989045985229093702941047087698893642061078386553033117906417075471949637211537483767081649 := rfl
  have hBridge19 : (q11EdgeS002G038082F03LogP4 * (q11EdgeS002G038082F03LogY ^ 2)) = q11EdgeS002G038082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F03LogY ^ 2) 4 q11EdgeS002G038082F03LogP4 q11EdgeS002G038082F03LogP5 q11EdgeS002G038082F03LogP4_exact hBridge19
theorem q11EdgeS002G038082F03LogP6_exact : (q11EdgeS002G038082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G038082F03LogP6 := by
  have hBridge1 : q11EdgeS002G038082F03LogP6 = N3.frac (371815758941227725179510665162676535394195421446929821439431925222829975634974979859225890312822060498573283506664557649068029230241) (20919426665229509159423975909209779499867841845384623280934530024809590355138424501578850445053817088878676293127051067592473520471101079510557506721) := rfl
  have hBridge2 : q11EdgeS002G038082F03LogP5 = N3.frac (43846994241941982233988023683276824652622005833010959098324778461642813835771517429703065487000817021389761201) (3985273653615006140761965667962339989045985229093702941047087698893642061078386553033117906417075471949637211537483767081649) := rfl
  have hBridge3 : q11EdgeS002G038082F03LogY = N3.frac (92086079321) (2291109334873) := rfl
  have hInt4 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92086079321 : Int) * (92086079321 : Int) * (5249181984342200453926129 : Int) = (8479846004713503821041 : Int) * 2291109334873 * 2291109334873 := rfl
  have hBridge8 : (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) = N3.frac (8479846004713503821041) (5249181984342200453926129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F03LogY ^ 2) = (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) := pow_two q11EdgeS002G038082F03LogY
  have hBridge10 : (q11EdgeS002G038082F03LogY ^ 2) = N3.frac (8479846004713503821041) (5249181984342200453926129) := hBridge9.trans hBridge8
  have hInt11 : (3985273653615006140761965667962339989045985229093702941047087698893642061078386553033117906417075471949637211537483767081649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20919426665229509159423975909209779499867841845384623280934530024809590355138424501578850445053817088878676293127051067592473520471101079510557506721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43846994241941982233988023683276824652622005833010959098324778461642813835771517429703065487000817021389761201 : Int) * (8479846004713503821041 : Int) * (20919426665229509159423975909209779499867841845384623280934530024809590355138424501578850445053817088878676293127051067592473520471101079510557506721 : Int) = (371815758941227725179510665162676535394195421446929821439431925222829975634974979859225890312822060498573283506664557649068029230241 : Int) * 3985273653615006140761965667962339989045985229093702941047087698893642061078386553033117906417075471949637211537483767081649 * 5249181984342200453926129 := rfl
  have hBridge15 : (q11EdgeS002G038082F03LogP5 * (q11EdgeS002G038082F03LogY ^ 2)) = N3.frac (371815758941227725179510665162676535394195421446929821439431925222829975634974979859225890312822060498573283506664557649068029230241) (20919426665229509159423975909209779499867841845384623280934530024809590355138424501578850445053817088878676293127051067592473520471101079510557506721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20919426665229509159423975909209779499867841845384623280934530024809590355138424501578850445053817088878676293127051067592473520471101079510557506721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20919426665229509159423975909209779499867841845384623280934530024809590355138424501578850445053817088878676293127051067592473520471101079510557506721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (371815758941227725179510665162676535394195421446929821439431925222829975634974979859225890312822060498573283506664557649068029230241 : Int) * 20919426665229509159423975909209779499867841845384623280934530024809590355138424501578850445053817088878676293127051067592473520471101079510557506721 = (371815758941227725179510665162676535394195421446929821439431925222829975634974979859225890312822060498573283506664557649068029230241 : Int) * 20919426665229509159423975909209779499867841845384623280934530024809590355138424501578850445053817088878676293127051067592473520471101079510557506721 := rfl
  have hBridge19 : (q11EdgeS002G038082F03LogP5 * (q11EdgeS002G038082F03LogY ^ 2)) = q11EdgeS002G038082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F03LogY ^ 2) 5 q11EdgeS002G038082F03LogP5 q11EdgeS002G038082F03LogP6 q11EdgeS002G038082F03LogP5_exact hBridge19
def q11EdgeS002G038082F03LogPositive : QI := ⟨((3899049446963 : Rat) / 1099511627776), ((974762361741 : Rat) / 274877906944)⟩
theorem q11EdgeS002G038082F03LogPositive_exact : logPos q11EdgeS002G038082F03LogArgument q11EdgeS002G038082F03LogK = q11EdgeS002G038082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G038082F03LogArgument q11EdgeS002G038082F03LogK q11EdgeS002G038082F03LogDown q11EdgeS002G038082F03LogUp q11EdgeS002G038082F03LogY q11EdgeS002G038082F03LogH0 q11EdgeS002G038082F03LogP6 q11EdgeS002G038082F03LogPositive
    q11EdgeS002G038082F03LogDown_exact q11EdgeS002G038082F03LogUp_exact q11EdgeS002G038082F03LogY_exact q11EdgeS002G038082F03LogH0_exact q11EdgeS002G038082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F03LogDown = N3.frac (1191597707097) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G038082F03LogUp = N3.frac (595798853549) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G038082F03LogY = N3.frac (92086079321) (2291109334873) := rfl
  have hBridge7 : q11EdgeS002G038082F03LogH0 = N3.frac (13816416375718554141999918525959154100690584649695949963177174112736952466509157878954787613377847852178219299998504919861185452) (13808973209775996277740211039489508062044338818809680690728158876666469741636609406259753545735166510305492937977381252937913785) := rfl
  have hBridge8 : q11EdgeS002G038082F03LogP6 = N3.frac (371815758941227725179510665162676535394195421446929821439431925222829975634974979859225890312822060498573283506664557649068029230241) (20919426665229509159423975909209779499867841845384623280934530024809590355138424501578850445053817088878676293127051067592473520471101079510557506721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1191597707097 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1191597707096 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G038082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2291109334873 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2291109334872 rfl
  have hInt15 : (0 : Int) * 2291109334873 ≤ (92086079321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92086079321 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G038082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13808973209775996277740211039489508062044338818809680690728158876666469741636609406259753545735166510305492937977381252937913785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31637867425928958733214298690171458753492376327798101988907703301971186329222032331242679388838200729231922425167756604336923029115567924305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92086079321 : Int) * (13816416375718554141999918525959154100690584649695949963177174112736952466509157878954787613377847852178219299998504919861185452 : Int) * (31637867425928958733214298690171458753492376327798101988907703301971186329222032331242679388838200729231922425167756604336923029115567924305 : Int) = (1272299614306382115091637594957012062122255598929766246841580284522122801238768908414342688738220778059952985088195419231745871841963238092 : Int) * 2291109334873 * 13808973209775996277740211039489508062044338818809680690728158876666469741636609406259753545735166510305492937977381252937913785 := rfl
  have hBridge21 : (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogH0) = N3.frac (1272299614306382115091637594957012062122255598929766246841580284522122801238768908414342688738220778059952985088195419231745871841963238092) (31637867425928958733214298690171458753492376327798101988907703301971186329222032331242679388838200729231922425167756604336923029115567924305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (31637867425928958733214298690171458753492376327798101988907703301971186329222032331242679388838200729231922425167756604336923029115567924305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31637867425928958733214298690171458753492376327798101988907703301971186329222032331242679388838200729231922425167756604336923029115567924305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1272299614306382115091637594957012062122255598929766246841580284522122801238768908414342688738220778059952985088195419231745871841963238092 : Int) * (31637867425928958733214298690171458753492376327798101988907703301971186329222032331242679388838200729231922425167756604336923029115567924305 : Int) = (2544599228612764230183275189914024124244511197859532493683160569044245602477537816828685377476441556119905970176390838463491743683926476184 : Int) * 1 * 31637867425928958733214298690171458753492376327798101988907703301971186329222032331242679388838200729231922425167756604336923029115567924305 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogH0)) = N3.frac (2544599228612764230183275189914024124244511197859532493683160569044245602477537816828685377476441556119905970176390838463491743683926476184) (31637867425928958733214298690171458753492376327798101988907703301971186329222032331242679388838200729231922425167756604336923029115567924305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20919426665229509159423975909209779499867841845384623280934530024809590355138424501578850445053817088878676293127051067592473520471101079510557506721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (47928693712898481166140126765158793344969201721781121150043582107000348747032791617657446581531190903190625167338991152755696572907409143895385697604967537181433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92086079321 : Int) * (371815758941227725179510665162676535394195421446929821439431925222829975634974979859225890312822060498573283506664557649068029230241 : Int) * (47928693712898481166140126765158793344969201721781121150043582107000348747032791617657446581531190903190625167338991152755696572907409143895385697604967537181433 : Int) = (34239055470659711278004808076135702806975343582337004128991894663249261736418803337167052749003377766430280192326133487811455821421119297946361 : Int) * 2291109334873 * 20919426665229509159423975909209779499867841845384623280934530024809590355138424501578850445053817088878676293127051067592473520471101079510557506721 := rfl
  have hBridge31 : (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogP6) = N3.frac (34239055470659711278004808076135702806975343582337004128991894663249261736418803337167052749003377766430280192326133487811455821421119297946361) (47928693712898481166140126765158793344969201721781121150043582107000348747032791617657446581531190903190625167338991152755696572907409143895385697604967537181433) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2291109334873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (92086079321 : Int) * (92086079321 : Int) * (5249181984342200453926129 : Int) = (8479846004713503821041 : Int) * 2291109334873 * 2291109334873 := rfl
  have hBridge36 : (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) = N3.frac (8479846004713503821041) (5249181984342200453926129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G038082F03LogY ^ 2) = (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogY) := pow_two q11EdgeS002G038082F03LogY
  have hBridge38 : (q11EdgeS002G038082F03LogY ^ 2) = N3.frac (8479846004713503821041) (5249181984342200453926129) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5249181984342200453926129 - (8479846004713503821041 : Int) * 1) * (5249181984342200453926129 : Int) = (5240702138337486950105088 : Int) * 1 * 5249181984342200453926129 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G038082F03LogY ^ 2)) = N3.frac (5240702138337486950105088) (5249181984342200453926129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (47928693712898481166140126765158793344969201721781121150043582107000348747032791617657446581531190903190625167338991152755696572907409143895385697604967537181433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5249181984342200453926129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (47851266802742804633384075662151960534688974430104411000928843139645338346507299885072733524724576741169233492247415072193975835377618239973151067147250251595776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5240702138337486950105088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (34239055470659711278004808076135702806975343582337004128991894663249261736418803337167052749003377766430280192326133487811455821421119297946361 : Int) * 5249181984342200453926129 * (47851266802742804633384075662151960534688974430104411000928843139645338346507299885072733524724576741169233492247415072193975835377618239973151067147250251595776 : Int) = (34239055470659711278004808076135702806975343582337004128991894663249261736418803337167052749003377766430280192326133487811455821421119297946361 : Int) * 47928693712898481166140126765158793344969201721781121150043582107000348747032791617657446581531190903190625167338991152755696572907409143895385697604967537181433 * (5240702138337486950105088 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogP6) / ((1 : Rat) - (q11EdgeS002G038082F03LogY ^ 2))) = N3.frac (34239055470659711278004808076135702806975343582337004128991894663249261736418803337167052749003377766430280192326133487811455821421119297946361) (47851266802742804633384075662151960534688974430104411000928843139645338346507299885072733524724576741169233492247415072193975835377618239973151067147250251595776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (47851266802742804633384075662151960534688974430104411000928843139645338346507299885072733524724576741169233492247415072193975835377618239973151067147250251595776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23925633401371402316692037831075980267344487215052205500464421569822669173253649942536366762362288370584616746123707536096987917688809119986575533573625125797888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (34239055470659711278004808076135702806975343582337004128991894663249261736418803337167052749003377766430280192326133487811455821421119297946361 : Int) * (23925633401371402316692037831075980267344487215052205500464421569822669173253649942536366762362288370584616746123707536096987917688809119986575533573625125797888 : Int) = (34239055470659711278004808076135702806975343582337004128991894663249261736418803337167052749003377766430280192326133487811455821421119297946361 : Int) * 1 * 47851266802742804633384075662151960534688974430104411000928843139645338346507299885072733524724576741169233492247415072193975835377618239973151067147250251595776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogP6) / ((1 : Rat) - (q11EdgeS002G038082F03LogY ^ 2)))) = N3.frac (34239055470659711278004808076135702806975343582337004128991894663249261736418803337167052749003377766430280192326133487811455821421119297946361) (23925633401371402316692037831075980267344487215052205500464421569822669173253649942536366762362288370584616746123707536096987917688809119986575533573625125797888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G038082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G038082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G038082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G038082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((595798853549 : Int) * 1099511627776 - (1191597707097 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G038082F03LogUp - q11EdgeS002G038082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1191597707097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1191597707097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1191597707097 : Int) = (1 : Int) * 1099511627776 * (1191597707097 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G038082F03LogUp - q11EdgeS002G038082F03LogDown) / q11EdgeS002G038082F03LogDown) = N3.frac (1) (1191597707097) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (31637867425928958733214298690171458753492376327798101988907703301971186329222032331242679388838200729231922425167756604336923029115567924305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (23925633401371402316692037831075980267344487215052205500464421569822669173253649942536366762362288370584616746123707536096987917688809119986575533573625125797888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1315909837075427127418062080709178914703946796827871302525543186340246804528950746839500171929925860382153921036803914485334335472884501599261654346549381918883840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2544599228612764230183275189914024124244511197859532493683160569044245602477537816828685377476441556119905970176390838463491743683926476184 : Int) * 23925633401371402316692037831075980267344487215052205500464421569822669173253649942536366762362288370584616746123707536096987917688809119986575533573625125797888 - (34239055470659711278004808076135702806975343582337004128991894663249261736418803337167052749003377766430280192326133487811455821421119297946361 : Int) * 31637867425928958733214298690171458753492376327798101988907703301971186329222032331242679388838200729231922425167756604336923029115567924305) * (1315909837075427127418062080709178914703946796827871302525543186340246804528950746839500171929925860382153921036803914485334335472884501599261654346549381918883840 : Int) = (105837195385736770403484455419072164760434303879701258861601169886283512770559391735105860057715463300563321414645817248480491015273646704741488649011789917150337 : Int) * 31637867425928958733214298690171458753492376327798101988907703301971186329222032331242679388838200729231922425167756604336923029115567924305 * 23925633401371402316692037831075980267344487215052205500464421569822669173253649942536366762362288370584616746123707536096987917688809119986575533573625125797888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogP6) / ((1 : Rat) - (q11EdgeS002G038082F03LogY ^ 2))))) = N3.frac (105837195385736770403484455419072164760434303879701258861601169886283512770559391735105860057715463300563321414645817248480491015273646704741488649011789917150337) (1315909837075427127418062080709178914703946796827871302525543186340246804528950746839500171929925860382153921036803914485334335472884501599261654346549381918883840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G038082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1315909837075427127418062080709178914703946796827871302525543186340246804528950746839500171929925860382153921036803914485334335472884501599261654346549381918883840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (25098988286503355549203149427589014333800254761273790407667983748249946680621161400594714583014027793543890400634840287882506093461694747910721861773479116800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((105837195385736770403484455419072164760434303879701258861601169886283512770559391735105860057715463300563321414645817248480491015273646704741488649011789917150337 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1315909837075427127418062080709178914703946796827871302525543186340246804528950746839500171929925860382153921036803914485334335472884501599261654346549381918883840) * (25098988286503355549203149427589014333800254761273790407667983748249946680621161400594714583014027793543890400634840287882506093461694747910721861773479116800000000000000000000 : Int) = (89005149127681413233957424604592938794308102803528397619411068166669215072503175895674082915085174465370503512295493332675904992533295714878119924902935330683640141335555742653 : Int) * 1315909837075427127418062080709178914703946796827871302525543186340246804528950746839500171929925860382153921036803914485334335472884501599261654346549381918883840 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogP6) / ((1 : Rat) - (q11EdgeS002G038082F03LogY ^ 2))))) + ((q11EdgeS002G038082F03LogK : Rat) * L2.lo)) = N3.frac (89005149127681413233957424604592938794308102803528397619411068166669215072503175895674082915085174465370503512295493332675904992533295714878119924902935330683640141335555742653) (25098988286503355549203149427589014333800254761273790407667983748249946680621161400594714583014027793543890400634840287882506093461694747910721861773479116800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (31637867425928958733214298690171458753492376327798101988907703301971186329222032331242679388838200729231922425167756604336923029115567924305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (23925633401371402316692037831075980267344487215052205500464421569822669173253649942536366762362288370584616746123707536096987917688809119986575533573625125797888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1315909837075427127418062080709178914703946796827871302525543186340246804528950746839500171929925860382153921036803914485334335472884501599261654346549381918883840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2544599228612764230183275189914024124244511197859532493683160569044245602477537816828685377476441556119905970176390838463491743683926476184 : Int) * 23925633401371402316692037831075980267344487215052205500464421569822669173253649942536366762362288370584616746123707536096987917688809119986575533573625125797888 + (34239055470659711278004808076135702806975343582337004128991894663249261736418803337167052749003377766430280192326133487811455821421119297946361 : Int) * 31637867425928958733214298690171458753492376327798101988907703301971186329222032331242679388838200729231922425167756604336923029115567924305) * (1315909837075427127418062080709178914703946796827871302525543186340246804528950746839500171929925860382153921036803914485334335472884501599261654346549381918883840 : Int) = (105837195385736774169780557191640405340963192254628567628888963943353966959667804692524651063783830388939123805017371555811312171148330364001629005334912691250047 : Int) * 31637867425928958733214298690171458753492376327798101988907703301971186329222032331242679388838200729231922425167756604336923029115567924305 * 23925633401371402316692037831075980267344487215052205500464421569822669173253649942536366762362288370584616746123707536096987917688809119986575533573625125797888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogP6) / ((1 : Rat) - (q11EdgeS002G038082F03LogY ^ 2))))) = N3.frac (105837195385736774169780557191640405340963192254628567628888963943353966959667804692524651063783830388939123805017371555811312171148330364001629005334912691250047) (1315909837075427127418062080709178914703946796827871302525543186340246804528950746839500171929925860382153921036803914485334335472884501599261654346549381918883840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1315909837075427127418062080709178914703946796827871302525543186340246804528950746839500171929925860382153921036803914485334335472884501599261654346549381918883840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1191597707097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (187987119582203875345437440101311273529135256689695900360791883762892400646992963834214310275703694340307703005257702069333476496126357371323093478078483131269120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((105837195385736774169780557191640405340963192254628567628888963943353966959667804692524651063783830388939123805017371555811312171148330364001629005334912691250047 : Int) * 1191597707097 + (1 : Int) * 1315909837075427127418062080709178914703946796827871302525543186340246804528950746839500171929925860382153921036803914485334335472884501599261654346549381918883840) * (187987119582203875345437440101311273529135256689695900360791883762892400646992963834214310275703694340307703005257702069333476496126357371323093478078483131269120 : Int) = (15119599340977299725446403573978983912516141684024438670888825508804340730990076358117093984187928325112415305157986509115529664422118236221920146930272262484681 : Int) * 1315909837075427127418062080709178914703946796827871302525543186340246804528950746839500171929925860382153921036803914485334335472884501599261654346549381918883840 * 1191597707097 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogP6) / ((1 : Rat) - (q11EdgeS002G038082F03LogY ^ 2))))) + ((q11EdgeS002G038082F03LogUp - q11EdgeS002G038082F03LogDown) / q11EdgeS002G038082F03LogDown)) = N3.frac (15119599340977299725446403573978983912516141684024438670888825508804340730990076358117093984187928325112415305157986509115529664422118236221920146930272262484681) (187987119582203875345437440101311273529135256689695900360791883762892400646992963834214310275703694340307703005257702069333476496126357371323093478078483131269120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G038082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (187987119582203875345437440101311273529135256689695900360791883762892400646992963834214310275703694340307703005257702069333476496126357371323093478078483131269120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3585569755214765078457592775369859190542893537324827201095426249749992382945880200084959226144861113363412914376405755411786584780242106844388837396211302400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((15119599340977299725446403573978983912516141684024438670888825508804340730990076358117093984187928325112415305157986509115529664422118236221920146930272262484681 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 187987119582203875345437440101311273529135256689695900360791883762892400646992963834214310275703694340307703005257702069333476496126357371323093478078483131269120) * (3585569755214765078457592775369859190542893537324827201095426249749992382945880200084959226144861113363412914376405755411786584780242106844388837396211302400000000000000000000 : Int) = (12715021303957496658983848958406285225250488440861416842642428134798739765854572206504092598486389115795239424369124490076984606915596157884435920648889689564255770312135783141 : Int) * 187987119582203875345437440101311273529135256689695900360791883762892400646992963834214310275703694340307703005257702069333476496126357371323093478078483131269120 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogP6) / ((1 : Rat) - (q11EdgeS002G038082F03LogY ^ 2))))) + ((q11EdgeS002G038082F03LogUp - q11EdgeS002G038082F03LogDown) / q11EdgeS002G038082F03LogDown)) + ((q11EdgeS002G038082F03LogK : Rat) * L2.hi)) = N3.frac (12715021303957496658983848958406285225250488440861416842642428134798739765854572206504092598486389115795239424369124490076984606915596157884435920648889689564255770312135783141) (3585569755214765078457592775369859190542893537324827201095426249749992382945880200084959226144861113363412914376405755411786584780242106844388837396211302400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (25098988286503355549203149427589014333800254761273790407667983748249946680621161400594714583014027793543890400634840287882506093461694747910721861773479116800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3899049446963 : Int) * 25098988286503355549203149427589014333800254761273790407667983748249946680621161400594714583014027793543890400634840287882506093461694747910721861773479116800000000000000000000 ≤ (89005149127681413233957424604592938794308102803528397619411068166669215072503175895674082915085174465370503512295493332675904992533295714878119924902935330683640141335555742653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 893674444339334297978946947077752120777504315000546270138308346023839678673268539615140016055851277984575941322294159910600277585445230567823500960328414471597229984582729728 rfl
  have hInt114 : (89005149127681413233957424604592938794308102803528397619411068166669215072503175895674082915085174465370503512295493332675904992533295714878119924902935330683640141335555742653 : Int) * 1099511627776 < ((3899049446963 : Int)+1) * 25098988286503355549203149427589014333800254761273790407667983748249946680621161400594714583014027793543890400634840287882506093461694747910721861773479116800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24205313842164021251224202480511262213022750446273244137529675402226107001947892860979574566958176515559314459312546127971905815876249517342898360813150702328402770015417270271 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogP6) / ((1 : Rat) - (q11EdgeS002G038082F03LogY ^ 2))))) + ((q11EdgeS002G038082F03LogK : Rat) * L2.lo))) = N3.frac (3899049446963) 1099511627776 := root129_rdn_cert (3899049446963 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3585569755214765078457592775369859190542893537324827201095426249749992382945880200084959226144861113363412914376405755411786584780242106844388837396211302400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3899049446964 : Int)-1) * 3585569755214765078457592775369859190542893537324827201095426249749992382945880200084959226144861113363412914376405755411786584780242106844388837396211302400000000000000000000 < (12715021303957496658983848958406285225250488440861416842642428134798739765854572206504092598486389115795239424369124490076984606915596157884435920648889689564255770312135783141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3436157785370926496903022099051476514454447366777700737200992369585083564930811053078115904493479562208377306514576984277138616107382058797661205648227550697190528497448124415 rfl
  have hInt118 : (12715021303957496658983848958406285225250488440861416842642428134798739765854572206504092598486389115795239424369124490076984606915596157884435920648889689564255770312135783141 : Int) * 1099511627776 ≤ (3899049446964 : Int) * 3585569755214765078457592775369859190542893537324827201095426249749992382945880200084959226144861113363412914376405755411786584780242106844388837396211302400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149411969843838581554570676318382676088446170547126463894433880164908818015069147006843321651381551155035607861828771134647968672860048046727631747983751702809471502551875584 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogP6) / ((1 : Rat) - (q11EdgeS002G038082F03LogY ^ 2))))) + ((q11EdgeS002G038082F03LogUp - q11EdgeS002G038082F03LogDown) / q11EdgeS002G038082F03LogDown)) + ((q11EdgeS002G038082F03LogK : Rat) * L2.hi))) = N3.frac (3899049446964) 1099511627776 := root129_rup_cert (3899049446964 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G038082F03LogPositive.lo = N3.frac (3899049446963) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G038082F03LogPositive.hi = N3.frac (974762361741) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3899049446963 : Int) * 1099511627776 = (3899049446963 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogP6) / ((1 : Rat) - (q11EdgeS002G038082F03LogY ^ 2))))) + ((q11EdgeS002G038082F03LogK : Rat) * L2.lo))) = q11EdgeS002G038082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3899049446964 : Int) * 274877906944 = (974762361741 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G038082F03LogY * q11EdgeS002G038082F03LogP6) / ((1 : Rat) - (q11EdgeS002G038082F03LogY ^ 2))))) + ((q11EdgeS002G038082F03LogUp - q11EdgeS002G038082F03LogDown) / q11EdgeS002G038082F03LogDown)) + ((q11EdgeS002G038082F03LogK : Rat) * L2.hi))) = q11EdgeS002G038082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G038082F03LogValue : QI := ⟨((3899049446963 : Rat) / 1099511627776), ((974762361741 : Rat) / 274877906944)⟩
theorem q11EdgeS002G038082F03LogValue_exact : logI q11EdgeS002G038082F03LogArgument = q11EdgeS002G038082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G038082F03LogArgument q11EdgeS002G038082F03LogK q11EdgeS002G038082F03LogPositive q11EdgeS002G038082F03LogValue q11EdgeS002G038082F03LogK_exact q11EdgeS002G038082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F03LogArgument = N3.frac (55091536488780129522563896342911812522949481) (1588565309224051698690396527212512025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1588565309224051698690396527212512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1588565309224051698690396527212512024999999 rfl
  have hInt7 : (0 : Int) * 1588565309224051698690396527212512025000000 < (55091536488780129522563896342911812522949481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55091536488780129522563896342911812522949480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G038082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082F03LogPositive.lo = N3.frac (3899049446963) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G038082F03LogPositive.hi = N3.frac (974762361741) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G038082F03LogValue.lo = N3.frac (3899049446963) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G038082F03LogValue.hi = N3.frac (974762361741) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3899049446963 : Int) * 1099511627776 = (3899049446963 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G038082F03LogPositive.lo = q11EdgeS002G038082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (974762361741 : Int) * 274877906944 = (974762361741 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G038082F03LogPositive.hi = q11EdgeS002G038082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G038082F03AtanMagnitude : Rat := ((7417780976768784003309 : Rat) / 260886698525000000000)
def q11EdgeS002G038082F03AtanReduced : Rat := ((260886698525000000000 : Rat) / 7417780976768784003309)
def q11EdgeS002G038082F03AtanRatio : Rat := ((260886698525000000000 : Rat) / 7417780976768784003309)
def q11EdgeS002G038082F03AtanDown : Rat := ((19335159629 : Rat) / 549755813888)
def q11EdgeS002G038082F03AtanUp : Rat := ((38670319259 : Rat) / 1099511627776)
def q11EdgeS002G038082F03AtanIndex : Nat := 0
theorem q11EdgeS002G038082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G038082F03AtanArgument = q11EdgeS002G038082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G038082F03AtanArgument = N3.frac (7417780976768784003309) (260886698525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt5 : (0 : Int) * 260886698525000000000 ≤ (7417780976768784003309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7417780976768784003309 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G038082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G038082F03AtanMagnitude = N3.frac (7417780976768784003309) (260886698525000000000) := rfl
  have hInt8 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7417780976768784003309 : Int) * 260886698525000000000 = (7417780976768784003309 : Int) * 260886698525000000000 := rfl
  have hBridge11 : q11EdgeS002G038082F03AtanArgument = q11EdgeS002G038082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G038082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G038082F03AtanMagnitude = q11EdgeS002G038082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G038082F03AtanMagnitude = N3.frac (7417780976768784003309) (260886698525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt5 : (1 : Int) * 260886698525000000000 < (7417780976768784003309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7156894278243784003308 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G038082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7417780976768784003309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7417780976768784003309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 260886698525000000000 * (7417780976768784003309 : Int) = (260886698525000000000 : Int) * 1 * (7417780976768784003309 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G038082F03AtanMagnitude) = N3.frac (260886698525000000000) (7417780976768784003309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G038082F03AtanReduced = N3.frac (260886698525000000000) (7417780976768784003309) := rfl
  have hInt14 : (7417780976768784003309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7417780976768784003309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (260886698525000000000 : Int) * 7417780976768784003309 = (260886698525000000000 : Int) * 7417780976768784003309 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G038082F03AtanMagnitude) = q11EdgeS002G038082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G038082F03AtanIndex_exact : atIdx q11EdgeS002G038082F03AtanReduced = q11EdgeS002G038082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G038082F03AtanReduced = N3.frac (260886698525000000000) (7417780976768784003309) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7417780976768784003309 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7417780976768784003308 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (260886698525000000000 : Int) * 8 < (1 : Int) * 7417780976768784003309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5330687388568784003308 rfl
  have hBridge13 : q11EdgeS002G038082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G038082F03AtanIndex]
theorem q11EdgeS002G038082F03AtanRatio_exact : (q11EdgeS002G038082F03AtanReduced - (q11EdgeS002G038082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G038082F03AtanReduced * ((q11EdgeS002G038082F03AtanIndex : Rat) / 4)) = q11EdgeS002G038082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G038082F03AtanReduced = N3.frac (260886698525000000000) (7417780976768784003309) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G038082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G038082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G038082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G038082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7417780976768784003309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7417780976768784003309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((260886698525000000000 : Int) * 1 - (0 : Int) * 7417780976768784003309) * (7417780976768784003309 : Int) = (260886698525000000000 : Int) * 7417780976768784003309 * 1 := rfl
  have hBridge16 : (q11EdgeS002G038082F03AtanReduced - ((q11EdgeS002G038082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (260886698525000000000) (7417780976768784003309) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7417780976768784003309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (260886698525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7417780976768784003309 * 1 := rfl
  have hBridge22 : (q11EdgeS002G038082F03AtanReduced * ((q11EdgeS002G038082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G038082F03AtanReduced * ((q11EdgeS002G038082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7417780976768784003309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7417780976768784003309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (260886698525000000000 : Int) * 1 * (7417780976768784003309 : Int) = (260886698525000000000 : Int) * 7417780976768784003309 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082F03AtanReduced - ((q11EdgeS002G038082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082F03AtanReduced * ((q11EdgeS002G038082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (260886698525000000000) (7417780976768784003309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G038082F03AtanRatio = N3.frac (260886698525000000000) (7417780976768784003309) := rfl
  have hInt35 : (7417780976768784003309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7417780976768784003309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (260886698525000000000 : Int) * 7417780976768784003309 = (260886698525000000000 : Int) * 7417780976768784003309 := rfl
  have hBridge38 : ((q11EdgeS002G038082F03AtanReduced - ((q11EdgeS002G038082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082F03AtanReduced * ((q11EdgeS002G038082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G038082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G038082F03AtanDown_exact : rdn q11EdgeS002G038082F03AtanRatio = q11EdgeS002G038082F03AtanDown := by
  have hBridge1 : q11EdgeS002G038082F03AtanRatio = N3.frac (260886698525000000000) (7417780976768784003309) := rfl
  have hInt2 : 0 < (7417780976768784003309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38670319258 : Int) * 7417780976768784003309 ≤ (260886698525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2761369573997641575278 rfl
  have hInt4 : (260886698525000000000 : Int) * 1099511627776 < ((38670319258 : Int)+1) * 7417780976768784003309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4656411402771142428030 rfl
  have hBridge5 : (rdn q11EdgeS002G038082F03AtanRatio) = N3.frac (38670319258) 1099511627776 := root129_rdn_cert (38670319258 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082F03AtanDown = N3.frac (19335159629) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38670319258 : Int) * 549755813888 = (19335159629 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G038082F03AtanRatio) = q11EdgeS002G038082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G038082F03AtanUp_exact : rup q11EdgeS002G038082F03AtanRatio = q11EdgeS002G038082F03AtanUp := by
  have hBridge1 : q11EdgeS002G038082F03AtanRatio = N3.frac (260886698525000000000) (7417780976768784003309) := rfl
  have hInt2 : 0 < (7417780976768784003309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38670319259 : Int)-1) * 7417780976768784003309 < (260886698525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2761369573997641575277 rfl
  have hInt4 : (260886698525000000000 : Int) * 1099511627776 ≤ (38670319259 : Int) * 7417780976768784003309 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4656411402771142428031 rfl
  have hBridge5 : (rup q11EdgeS002G038082F03AtanRatio) = N3.frac (38670319259) 1099511627776 := root129_rup_cert (38670319259 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082F03AtanUp = N3.frac (38670319259) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38670319259 : Int) * 1099511627776 = (38670319259 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G038082F03AtanRatio) = q11EdgeS002G038082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G038082F03AtanH0 : Rat := ((8734188798813931031031511868326821423541826421326948750123989680308773238934329127867108392091741852401521865261104486957 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G038082F03AtanH1 : Rat := ((9629826739754388760996413428375830694296728306697445035925084267140584063511127018190733512765083 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G038082F03AtanH2 : Rat := ((19114753486838141302170011443779286154845387671391539937476045070350269917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G038082F03AtanH3 : Rat := ((9034350052649576848625831380256465694097508438959 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G038082F03AtanH4 : Rat := ((3321181368359320027683215 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G038082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082F03AtanP1 : Rat := ((373848397878911417641 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G038082F03AtanP2 : Rat := ((139762624596628858952656023013712326004881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G038082F03AtanP3 : Rat := ((52250033288801437040839519307682601785285197656862509595505721 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G038082F03AtanP4 : Rat := ((19533591234138206118664190426749960389710515729422495827762851980990135726435824161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G038082F03AtanP5 : Rat := ((7302601787704116397134420867019022488703160053848952010300285291456892714309748760122431490552709424201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G038082F03AtanP6 : Rat := ((2730065978680858315068844499915098920177848392226018699745593454709037715466796977219334226031199372329919394455041743729841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G038082F03AtanH6_exact : hsum (-q11EdgeS002G038082F03AtanDown ^ 2) 6 0 = q11EdgeS002G038082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G038082F03AtanDown = N3.frac (19335159629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19335159629 : Int) * (19335159629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (373848397878911417641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F03AtanDown ^ 2) = (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) := pow_two q11EdgeS002G038082F03AtanDown
  have hBridge8 : (q11EdgeS002G038082F03AtanDown ^ 2) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F03AtanDown ^ 2)) = N3.frac (-373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G038082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G038082F03AtanH5_exact : hsum (-q11EdgeS002G038082F03AtanDown ^ 2) 5 1 = q11EdgeS002G038082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G038082F03AtanDown = N3.frac (19335159629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19335159629 : Int) * (19335159629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (373848397878911417641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F03AtanDown ^ 2) = (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) := pow_two q11EdgeS002G038082F03AtanDown
  have hBridge8 : (q11EdgeS002G038082F03AtanDown ^ 2) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F03AtanDown ^ 2)) = N3.frac (-373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-373848397878911417641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F03AtanDown ^ 2)) * q11EdgeS002G038082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082F03AtanDown ^ 2)) * q11EdgeS002G038082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082F03AtanDown ^ 2)) * q11EdgeS002G038082F03AtanH6)) = q11EdgeS002G038082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F03AtanDown ^ 2) 5 0 q11EdgeS002G038082F03AtanH6 q11EdgeS002G038082F03AtanH5 q11EdgeS002G038082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3d4926a75915f401 : q11EdgeS002G038082F03AtanH4 = N3.frac (3321181368359320027683215) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G038082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F03AtanH4_exact : hsum (-q11EdgeS002G038082F03AtanDown ^ 2) 4 2 = q11EdgeS002G038082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G038082F03AtanDown = N3.frac (19335159629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19335159629 : Int) * (19335159629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (373848397878911417641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F03AtanDown ^ 2) = (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) := pow_two q11EdgeS002G038082F03AtanDown
  have hBridge8 : (q11EdgeS002G038082F03AtanDown ^ 2) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F03AtanDown ^ 2)) = N3.frac (-373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F03AtanH4 = N3.frac (3321181368359320027683215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3d4926a75915f401
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-373848397878911417641 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-373848397878911417641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F03AtanDown ^ 2)) * q11EdgeS002G038082F03AtanH5) = N3.frac (-373848397878911417641) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-373848397878911417641 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321181368359320027683215 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082F03AtanDown ^ 2)) * q11EdgeS002G038082F03AtanH5)) = N3.frac (3321181368359320027683215) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321181368359320027683215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321181368359320027683215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082F03AtanDown ^ 2)) * q11EdgeS002G038082F03AtanH5)) = q11EdgeS002G038082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F03AtanDown ^ 2) 4 1 q11EdgeS002G038082F03AtanH5 q11EdgeS002G038082F03AtanH4 q11EdgeS002G038082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e5dbad43f6cae51d : q11EdgeS002G038082F03AtanH3 = N3.frac (9034350052649576848625831380256465694097508438959) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G038082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F03AtanH3_exact : hsum (-q11EdgeS002G038082F03AtanDown ^ 2) 3 3 = q11EdgeS002G038082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G038082F03AtanDown = N3.frac (19335159629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19335159629 : Int) * (19335159629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (373848397878911417641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F03AtanDown ^ 2) = (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) := pow_two q11EdgeS002G038082F03AtanDown
  have hBridge8 : (q11EdgeS002G038082F03AtanDown ^ 2) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F03AtanDown ^ 2)) = N3.frac (-373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F03AtanH3 = N3.frac (9034350052649576848625831380256465694097508438959) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e5dbad43f6cae51d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F03AtanH4 = N3.frac (3321181368359320027683215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3d4926a75915f401
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-373848397878911417641 : Int) * (3321181368359320027683215 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1241618333626422537066931739362212860510595815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F03AtanDown ^ 2)) * q11EdgeS002G038082F03AtanH4) = N3.frac (-1241618333626422537066931739362212860510595815) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1241618333626422537066931739362212860510595815 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9034350052649576848625831380256465694097508438959 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082F03AtanDown ^ 2)) * q11EdgeS002G038082F03AtanH4)) = N3.frac (9034350052649576848625831380256465694097508438959) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9034350052649576848625831380256465694097508438959 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9034350052649576848625831380256465694097508438959 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082F03AtanDown ^ 2)) * q11EdgeS002G038082F03AtanH4)) = q11EdgeS002G038082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F03AtanDown ^ 2) 3 2 q11EdgeS002G038082F03AtanH4 q11EdgeS002G038082F03AtanH3 q11EdgeS002G038082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_50e9d4914854a719 : q11EdgeS002G038082F03AtanH2 = N3.frac (19114753486838141302170011443779286154845387671391539937476045070350269917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G038082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F03AtanH2_exact : hsum (-q11EdgeS002G038082F03AtanDown ^ 2) 2 4 = q11EdgeS002G038082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G038082F03AtanDown = N3.frac (19335159629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19335159629 : Int) * (19335159629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (373848397878911417641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F03AtanDown ^ 2) = (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) := pow_two q11EdgeS002G038082F03AtanDown
  have hBridge8 : (q11EdgeS002G038082F03AtanDown ^ 2) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F03AtanDown ^ 2)) = N3.frac (-373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F03AtanH2 = N3.frac (19114753486838141302170011443779286154845387671391539937476045070350269917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_50e9d4914854a719
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F03AtanH3 = N3.frac (9034350052649576848625831380256465694097508438959) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e5dbad43f6cae51d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-373848397878911417641 : Int) * (9034350052649576848625831380256465694097508438959 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-3377477293060303319826361290525679869817279892954318686894415604275719 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F03AtanDown ^ 2)) * q11EdgeS002G038082F03AtanH3) = N3.frac (-3377477293060303319826361290525679869817279892954318686894415604275719) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-3377477293060303319826361290525679869817279892954318686894415604275719 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19114753486838141302170011443779286154845387671391539937476045070350269917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082F03AtanDown ^ 2)) * q11EdgeS002G038082F03AtanH3)) = N3.frac (19114753486838141302170011443779286154845387671391539937476045070350269917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19114753486838141302170011443779286154845387671391539937476045070350269917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19114753486838141302170011443779286154845387671391539937476045070350269917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082F03AtanDown ^ 2)) * q11EdgeS002G038082F03AtanH3)) = q11EdgeS002G038082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F03AtanDown ^ 2) 2 3 q11EdgeS002G038082F03AtanH3 q11EdgeS002G038082F03AtanH2 q11EdgeS002G038082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e472d5eb23f0a79b : q11EdgeS002G038082F03AtanH1 = N3.frac (9629826739754388760996413428375830694296728306697445035925084267140584063511127018190733512765083) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G038082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F03AtanH1_exact : hsum (-q11EdgeS002G038082F03AtanDown ^ 2) 1 5 = q11EdgeS002G038082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G038082F03AtanDown = N3.frac (19335159629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19335159629 : Int) * (19335159629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (373848397878911417641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F03AtanDown ^ 2) = (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) := pow_two q11EdgeS002G038082F03AtanDown
  have hBridge8 : (q11EdgeS002G038082F03AtanDown ^ 2) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F03AtanDown ^ 2)) = N3.frac (-373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F03AtanH1 = N3.frac (9629826739754388760996413428375830694296728306697445035925084267140584063511127018190733512765083) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e472d5eb23f0a79b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F03AtanH2 = N3.frac (19114753486838141302170011443779286154845387671391539937476045070350269917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_50e9d4914854a719
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-373848397878911417641 : Int) * (19114753486838141302170011443779286154845387671391539937476045070350269917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-7146019966904774809250910006328260258442487528859453484419861901071339913247338358177465405797 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F03AtanDown ^ 2)) * q11EdgeS002G038082F03AtanH2) = N3.frac (-7146019966904774809250910006328260258442487528859453484419861901071339913247338358177465405797) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-7146019966904774809250910006328260258442487528859453484419861901071339913247338358177465405797 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9629826739754388760996413428375830694296728306697445035925084267140584063511127018190733512765083 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082F03AtanDown ^ 2)) * q11EdgeS002G038082F03AtanH2)) = N3.frac (9629826739754388760996413428375830694296728306697445035925084267140584063511127018190733512765083) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9629826739754388760996413428375830694296728306697445035925084267140584063511127018190733512765083 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9629826739754388760996413428375830694296728306697445035925084267140584063511127018190733512765083 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082F03AtanDown ^ 2)) * q11EdgeS002G038082F03AtanH2)) = q11EdgeS002G038082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F03AtanDown ^ 2) 1 4 q11EdgeS002G038082F03AtanH2 q11EdgeS002G038082F03AtanH1 q11EdgeS002G038082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_88047a82febad7f6 : q11EdgeS002G038082F03AtanH0 = N3.frac (8734188798813931031031511868326821423541826421326948750123989680308773238934329127867108392091741852401521865261104486957) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G038082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F03AtanH0_exact : hsum (-q11EdgeS002G038082F03AtanDown ^ 2) 0 6 = q11EdgeS002G038082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G038082F03AtanDown = N3.frac (19335159629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19335159629 : Int) * (19335159629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (373848397878911417641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F03AtanDown ^ 2) = (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) := pow_two q11EdgeS002G038082F03AtanDown
  have hBridge8 : (q11EdgeS002G038082F03AtanDown ^ 2) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F03AtanDown ^ 2)) = N3.frac (-373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F03AtanH0 = N3.frac (8734188798813931031031511868326821423541826421326948750123989680308773238934329127867108392091741852401521865261104486957) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_88047a82febad7f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F03AtanH1 = N3.frac (9629826739754388760996413428375830694296728306697445035925084267140584063511127018190733512765083) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e472d5eb23f0a79b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-373848397878911417641 : Int) * (9629826739754388760996413428375830694296728306697445035925084267140584063511127018190733512765083 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-3600095298508679083488064281026373872656559291468702960223865016758021112892297320119292591537040103755957869335029203 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F03AtanDown ^ 2)) * q11EdgeS002G038082F03AtanH1) = N3.frac (-3600095298508679083488064281026373872656559291468702960223865016758021112892297320119292591537040103755957869335029203) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-3600095298508679083488064281026373872656559291468702960223865016758021112892297320119292591537040103755957869335029203 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8734188798813931031031511868326821423541826421326948750123989680308773238934329127867108392091741852401521865261104486957 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082F03AtanDown ^ 2)) * q11EdgeS002G038082F03AtanH1)) = N3.frac (8734188798813931031031511868326821423541826421326948750123989680308773238934329127867108392091741852401521865261104486957) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8734188798813931031031511868326821423541826421326948750123989680308773238934329127867108392091741852401521865261104486957 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8734188798813931031031511868326821423541826421326948750123989680308773238934329127867108392091741852401521865261104486957 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082F03AtanDown ^ 2)) * q11EdgeS002G038082F03AtanH1)) = q11EdgeS002G038082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F03AtanDown ^ 2) 0 5 q11EdgeS002G038082F03AtanH1 q11EdgeS002G038082F03AtanH0 q11EdgeS002G038082F03AtanH1_exact hBridge33
theorem q11EdgeS002G038082F03AtanP0_exact : (q11EdgeS002G038082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G038082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G038082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b115aad180aa2aff : q11EdgeS002G038082F03AtanP1 = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G038082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F03AtanP1_exact : (q11EdgeS002G038082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G038082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G038082F03AtanP1 = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b115aad180aa2aff
  have hBridge2 : q11EdgeS002G038082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082F03AtanDown = N3.frac (19335159629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19335159629 : Int) * (19335159629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (373848397878911417641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F03AtanDown ^ 2) = (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) := pow_two q11EdgeS002G038082F03AtanDown
  have hBridge10 : (q11EdgeS002G038082F03AtanDown ^ 2) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (373848397878911417641 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (373848397878911417641 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F03AtanP0 * (q11EdgeS002G038082F03AtanDown ^ 2)) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (373848397878911417641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (373848397878911417641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F03AtanP0 * (q11EdgeS002G038082F03AtanDown ^ 2)) = q11EdgeS002G038082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F03AtanDown ^ 2) 0 q11EdgeS002G038082F03AtanP0 q11EdgeS002G038082F03AtanP1 q11EdgeS002G038082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fba2ac76a2d2cec9 : q11EdgeS002G038082F03AtanP2 = N3.frac (139762624596628858952656023013712326004881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G038082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F03AtanP2_exact : (q11EdgeS002G038082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G038082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G038082F03AtanP2 = N3.frac (139762624596628858952656023013712326004881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fba2ac76a2d2cec9
  have hBridge2 : q11EdgeS002G038082F03AtanP1 = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b115aad180aa2aff
  have hBridge3 : q11EdgeS002G038082F03AtanDown = N3.frac (19335159629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19335159629 : Int) * (19335159629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (373848397878911417641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F03AtanDown ^ 2) = (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) := pow_two q11EdgeS002G038082F03AtanDown
  have hBridge10 : (q11EdgeS002G038082F03AtanDown ^ 2) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (373848397878911417641 : Int) * (373848397878911417641 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (139762624596628858952656023013712326004881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F03AtanP1 * (q11EdgeS002G038082F03AtanDown ^ 2)) = N3.frac (139762624596628858952656023013712326004881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (139762624596628858952656023013712326004881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (139762624596628858952656023013712326004881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F03AtanP1 * (q11EdgeS002G038082F03AtanDown ^ 2)) = q11EdgeS002G038082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F03AtanDown ^ 2) 1 q11EdgeS002G038082F03AtanP1 q11EdgeS002G038082F03AtanP2 q11EdgeS002G038082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7607bdd8a95a8bfb : q11EdgeS002G038082F03AtanP3 = N3.frac (52250033288801437040839519307682601785285197656862509595505721) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G038082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F03AtanP3_exact : (q11EdgeS002G038082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G038082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G038082F03AtanP3 = N3.frac (52250033288801437040839519307682601785285197656862509595505721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7607bdd8a95a8bfb
  have hBridge2 : q11EdgeS002G038082F03AtanP2 = N3.frac (139762624596628858952656023013712326004881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fba2ac76a2d2cec9
  have hBridge3 : q11EdgeS002G038082F03AtanDown = N3.frac (19335159629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19335159629 : Int) * (19335159629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (373848397878911417641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F03AtanDown ^ 2) = (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) := pow_two q11EdgeS002G038082F03AtanDown
  have hBridge10 : (q11EdgeS002G038082F03AtanDown ^ 2) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (139762624596628858952656023013712326004881 : Int) * (373848397878911417641 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (52250033288801437040839519307682601785285197656862509595505721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F03AtanP2 * (q11EdgeS002G038082F03AtanDown ^ 2)) = N3.frac (52250033288801437040839519307682601785285197656862509595505721) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52250033288801437040839519307682601785285197656862509595505721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (52250033288801437040839519307682601785285197656862509595505721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F03AtanP2 * (q11EdgeS002G038082F03AtanDown ^ 2)) = q11EdgeS002G038082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F03AtanDown ^ 2) 2 q11EdgeS002G038082F03AtanP2 q11EdgeS002G038082F03AtanP3 q11EdgeS002G038082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_21d2153cdb27dcc1 : q11EdgeS002G038082F03AtanP4 = N3.frac (19533591234138206118664190426749960389710515729422495827762851980990135726435824161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G038082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F03AtanP4_exact : (q11EdgeS002G038082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G038082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G038082F03AtanP4 = N3.frac (19533591234138206118664190426749960389710515729422495827762851980990135726435824161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_21d2153cdb27dcc1
  have hBridge2 : q11EdgeS002G038082F03AtanP3 = N3.frac (52250033288801437040839519307682601785285197656862509595505721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7607bdd8a95a8bfb
  have hBridge3 : q11EdgeS002G038082F03AtanDown = N3.frac (19335159629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19335159629 : Int) * (19335159629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (373848397878911417641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F03AtanDown ^ 2) = (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) := pow_two q11EdgeS002G038082F03AtanDown
  have hBridge10 : (q11EdgeS002G038082F03AtanDown ^ 2) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52250033288801437040839519307682601785285197656862509595505721 : Int) * (373848397878911417641 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (19533591234138206118664190426749960389710515729422495827762851980990135726435824161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F03AtanP3 * (q11EdgeS002G038082F03AtanDown ^ 2)) = N3.frac (19533591234138206118664190426749960389710515729422495827762851980990135726435824161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19533591234138206118664190426749960389710515729422495827762851980990135726435824161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (19533591234138206118664190426749960389710515729422495827762851980990135726435824161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F03AtanP3 * (q11EdgeS002G038082F03AtanDown ^ 2)) = q11EdgeS002G038082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F03AtanDown ^ 2) 3 q11EdgeS002G038082F03AtanP3 q11EdgeS002G038082F03AtanP4 q11EdgeS002G038082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ae42eeb96a6f52b3 : q11EdgeS002G038082F03AtanP5 = N3.frac (7302601787704116397134420867019022488703160053848952010300285291456892714309748760122431490552709424201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G038082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F03AtanP5_exact : (q11EdgeS002G038082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G038082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G038082F03AtanP5 = N3.frac (7302601787704116397134420867019022488703160053848952010300285291456892714309748760122431490552709424201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ae42eeb96a6f52b3
  have hBridge2 : q11EdgeS002G038082F03AtanP4 = N3.frac (19533591234138206118664190426749960389710515729422495827762851980990135726435824161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_21d2153cdb27dcc1
  have hBridge3 : q11EdgeS002G038082F03AtanDown = N3.frac (19335159629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19335159629 : Int) * (19335159629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (373848397878911417641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F03AtanDown ^ 2) = (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) := pow_two q11EdgeS002G038082F03AtanDown
  have hBridge10 : (q11EdgeS002G038082F03AtanDown ^ 2) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19533591234138206118664190426749960389710515729422495827762851980990135726435824161 : Int) * (373848397878911417641 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (7302601787704116397134420867019022488703160053848952010300285291456892714309748760122431490552709424201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F03AtanP4 * (q11EdgeS002G038082F03AtanDown ^ 2)) = N3.frac (7302601787704116397134420867019022488703160053848952010300285291456892714309748760122431490552709424201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7302601787704116397134420867019022488703160053848952010300285291456892714309748760122431490552709424201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (7302601787704116397134420867019022488703160053848952010300285291456892714309748760122431490552709424201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F03AtanP4 * (q11EdgeS002G038082F03AtanDown ^ 2)) = q11EdgeS002G038082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F03AtanDown ^ 2) 4 q11EdgeS002G038082F03AtanP4 q11EdgeS002G038082F03AtanP5 q11EdgeS002G038082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_87722bae6400a6e4 : q11EdgeS002G038082F03AtanP6 = N3.frac (2730065978680858315068844499915098920177848392226018699745593454709037715466796977219334226031199372329919394455041743729841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G038082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F03AtanP6_exact : (q11EdgeS002G038082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G038082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G038082F03AtanP6 = N3.frac (2730065978680858315068844499915098920177848392226018699745593454709037715466796977219334226031199372329919394455041743729841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_87722bae6400a6e4
  have hBridge2 : q11EdgeS002G038082F03AtanP5 = N3.frac (7302601787704116397134420867019022488703160053848952010300285291456892714309748760122431490552709424201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ae42eeb96a6f52b3
  have hBridge3 : q11EdgeS002G038082F03AtanDown = N3.frac (19335159629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19335159629 : Int) * (19335159629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (373848397878911417641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F03AtanDown ^ 2) = (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanDown) := pow_two q11EdgeS002G038082F03AtanDown
  have hBridge10 : (q11EdgeS002G038082F03AtanDown ^ 2) = N3.frac (373848397878911417641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7302601787704116397134420867019022488703160053848952010300285291456892714309748760122431490552709424201 : Int) * (373848397878911417641 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2730065978680858315068844499915098920177848392226018699745593454709037715466796977219334226031199372329919394455041743729841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F03AtanP5 * (q11EdgeS002G038082F03AtanDown ^ 2)) = N3.frac (2730065978680858315068844499915098920177848392226018699745593454709037715466796977219334226031199372329919394455041743729841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2730065978680858315068844499915098920177848392226018699745593454709037715466796977219334226031199372329919394455041743729841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2730065978680858315068844499915098920177848392226018699745593454709037715466796977219334226031199372329919394455041743729841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F03AtanP5 * (q11EdgeS002G038082F03AtanDown ^ 2)) = q11EdgeS002G038082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F03AtanDown ^ 2) 5 q11EdgeS002G038082F03AtanP5 q11EdgeS002G038082F03AtanP6 q11EdgeS002G038082F03AtanP5_exact hBridge19
def q11EdgeS002G038082F03AtanSeries : QI := ⟨((663518981585428875936879998206878495288320729316616607937019567838855767705153351880642930033690513933520261330577094704807181990669549997261180037238832731 : Rat) / (45045 * 2 ^ 507)), ((663518981602594301528394829196668313623812079946828722463460175002673997754393961208457894599774296738602495749096975392687239661018012858219510421612708261 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G038082F03AtanShifted : QI := ⟨((663518981585428875936879998206878495288320729316616607937019567838855767705153351880642930033690513933520261330577094704807181990669549997261180037238832731 : Rat) / (45045 * 2 ^ 507)), ((663518981602594301528394829196668313623812079946828722463460175002673997754393961208457894599774296738602495749096975392687239661018012858219510421612708261 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G038082F03AtanPositive : QI := ⟨((552807587257897220017185306825085481858174551427574868614824317991986769859352572519885210389253263724600674467623805722282527086781293282754389147014892964223112054007471 : Rat) / (859165191650390625 * 2 ^ 507)), ((552807587258224624529321437237124401556464948952639634639716433344250879208647168610590791797865989261193178039251706922644761959784777372340052996461836177671747106806097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G038082F03AtanValue : QI := ⟨((844227219825 : Rat) / 549755813888), ((422113609913 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_5678d4c58645d5e2 : q11EdgeS002G038082F03AtanSeries.lo = N3.frac (663518981585428875936879998206878495288320729316616607937019567838855767705153351880642930033690513933520261330577094704807181990669549997261180037238832731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G038082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7d9e8690b8725ba : q11EdgeS002G038082F03AtanSeries.hi = N3.frac (663518981602594301528394829196668313623812079946828722463460175002673997754393961208457894599774296738602495749096975392687239661018012858219510421612708261) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G038082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F03AtanSeries_exact : atser q11EdgeS002G038082F03AtanRatio = q11EdgeS002G038082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G038082F03AtanRatio q11EdgeS002G038082F03AtanDown q11EdgeS002G038082F03AtanUp q11EdgeS002G038082F03AtanH0 q11EdgeS002G038082F03AtanP6 q11EdgeS002G038082F03AtanSeries
    q11EdgeS002G038082F03AtanDown_exact q11EdgeS002G038082F03AtanUp_exact q11EdgeS002G038082F03AtanH0_exact q11EdgeS002G038082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F03AtanDown = N3.frac (19335159629) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G038082F03AtanUp = N3.frac (38670319259) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G038082F03AtanH0 = N3.frac (8734188798813931031031511868326821423541826421326948750123989680308773238934329127867108392091741852401521865261104486957) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_88047a82febad7f6
  have hBridge7 : q11EdgeS002G038082F03AtanP6 = N3.frac (2730065978680858315068844499915098920177848392226018699745593454709037715466796977219334226031199372329919394455041743729841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_87722bae6400a6e4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (19335159629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19335159629 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G038082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (19335159629 : Int) * (8734188798813931031031511868326821423541826421326948750123989680308773238934329127867108392091741852401521865261104486957 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (168876934654891122353990834503307121366358232414566364083149374011118808583958611535334893059739349928843582267357285020161743458953 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanH0) = N3.frac (168876934654891122353990834503307121366358232414566364083149374011118808583958611535334893059739349928843582267357285020161743458953) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19335159629 : Int) * (2730065978680858315068844499915098920177848392226018699745593454709037715466796977219334226031199372329919394455041743729841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (52786261495496506368588084530437114568964227733451074206720071136136825977532001803870503805416406998323597144491249578874985585788989 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanP6) = N3.frac (52786261495496506368588084530437114568964227733451074206720071136136825977532001803870503805416406998323597144491249578874985585788989) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (52786261495496506368588084530437114568964227733451074206720071136136825977532001803870503805416406998323597144491249578874985585788989 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (52786261495496506368588084530437114568964227733451074206720071136136825977532001803870503805416406998323597144491249578874985585788989 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanP6) / (13 : Rat)) = N3.frac (52786261495496506368588084530437114568964227733451074206720071136136825977532001803870503805416406998323597144491249578874985585788989) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((168876934654891122353990834503307121366358232414566364083149374011118808583958611535334893059739349928843582267357285020161743458953 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (52786261495496506368588084530437114568964227733451074206720071136136825977532001803870503805416406998323597144491249578874985585788989 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (663518981585428875936879998206878495288320729316616607937019567838855767705153351880642930033690513933520261330577094704807181990669549997261180037238832731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanH0) - ((q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanP6) / (13 : Rat))) = N3.frac (663518981585428875936879998206878495288320729316616607937019567838855767705153351880642930033690513933520261330577094704807181990669549997261180037238832731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((168876934654891122353990834503307121366358232414566364083149374011118808583958611535334893059739349928843582267357285020161743458953 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (52786261495496506368588084530437114568964227733451074206720071136136825977532001803870503805416406998323597144491249578874985585788989 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (663518981585428876302688790370669284422636155112545811899941666031671711957723444854071134057987286434342852702112795203189710201993909578864830146756526501 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanH0) + ((q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanP6) / (13 : Rat))) = N3.frac (663518981585428876302688790370669284422636155112545811899941666031671711957723444854071134057987286434342852702112795203189710201993909578864830146756526501) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((38670319259 : Int) * 549755813888 - (19335159629 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G038082F03AtanUp - q11EdgeS002G038082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((663518981585428876302688790370669284422636155112545811899941666031671711957723444854071134057987286434342852702112795203189710201993909578864830146756526501 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (663518981602594301528394829196668313623812079946828722463460175002673997754393961208457894599774296738602495749096975392687239661018012858219510421612708261 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanH0) + ((q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G038082F03AtanUp - q11EdgeS002G038082F03AtanDown)) = N3.frac (663518981602594301528394829196668313623812079946828722463460175002673997754393961208457894599774296738602495749096975392687239661018012858219510421612708261) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G038082F03AtanSeries.lo = N3.frac (663518981585428875936879998206878495288320729316616607937019567838855767705153351880642930033690513933520261330577094704807181990669549997261180037238832731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5678d4c58645d5e2
  have hBridge52 : q11EdgeS002G038082F03AtanSeries.hi = N3.frac (663518981602594301528394829196668313623812079946828722463460175002673997754393961208457894599774296738602495749096975392687239661018012858219510421612708261) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c7d9e8690b8725ba
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (663518981585428875936879998206878495288320729316616607937019567838855767705153351880642930033690513933520261330577094704807181990669549997261180037238832731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (663518981585428875936879998206878495288320729316616607937019567838855767705153351880642930033690513933520261330577094704807181990669549997261180037238832731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanH0) - ((q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanP6) / (13 : Rat))) = q11EdgeS002G038082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (663518981602594301528394829196668313623812079946828722463460175002673997754393961208457894599774296738602495749096975392687239661018012858219510421612708261 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (663518981602594301528394829196668313623812079946828722463460175002673997754393961208457894599774296738602495749096975392687239661018012858219510421612708261 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanH0) + ((q11EdgeS002G038082F03AtanDown * q11EdgeS002G038082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G038082F03AtanUp - q11EdgeS002G038082F03AtanDown)) = q11EdgeS002G038082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d6ab8a9d3c0ce3ff : q11EdgeS002G038082F03AtanShifted.lo = N3.frac (663518981585428875936879998206878495288320729316616607937019567838855767705153351880642930033690513933520261330577094704807181990669549997261180037238832731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G038082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b3667ba20c4f39e2 : q11EdgeS002G038082F03AtanShifted.hi = N3.frac (663518981602594301528394829196668313623812079946828722463460175002673997754393961208457894599774296738602495749096975392687239661018012858219510421612708261) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G038082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F03AtanShifted_exact : atanS q11EdgeS002G038082F03AtanReduced = q11EdgeS002G038082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G038082F03AtanReduced q11EdgeS002G038082F03AtanRatio q11EdgeS002G038082F03AtanIndex q11EdgeS002G038082F03AtanSeries q11EdgeS002G038082F03AtanShifted
    q11EdgeS002G038082F03AtanIndex_exact q11EdgeS002G038082F03AtanRatio_exact q11EdgeS002G038082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F03AtanSeries.lo = N3.frac (663518981585428875936879998206878495288320729316616607937019567838855767705153351880642930033690513933520261330577094704807181990669549997261180037238832731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5678d4c58645d5e2
  have hBridge5 : q11EdgeS002G038082F03AtanSeries.hi = N3.frac (663518981602594301528394829196668313623812079946828722463460175002673997754393961208457894599774296738602495749096975392687239661018012858219510421612708261) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c7d9e8690b8725ba
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (663518981585428875936879998206878495288320729316616607937019567838855767705153351880642930033690513933520261330577094704807181990669549997261180037238832731 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (663518981585428875936879998206878495288320729316616607937019567838855767705153351880642930033690513933520261330577094704807181990669549997261180037238832731 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G038082F03AtanSeries.lo) = N3.frac (663518981585428875936879998206878495288320729316616607937019567838855767705153351880642930033690513933520261330577094704807181990669549997261180037238832731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (663518981602594301528394829196668313623812079946828722463460175002673997754393961208457894599774296738602495749096975392687239661018012858219510421612708261 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (663518981602594301528394829196668313623812079946828722463460175002673997754393961208457894599774296738602495749096975392687239661018012858219510421612708261 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G038082F03AtanSeries.hi) = N3.frac (663518981602594301528394829196668313623812079946828722463460175002673997754393961208457894599774296738602495749096975392687239661018012858219510421612708261) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G038082F03AtanShifted.lo = N3.frac (663518981585428875936879998206878495288320729316616607937019567838855767705153351880642930033690513933520261330577094704807181990669549997261180037238832731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6ab8a9d3c0ce3ff
  have hBridge17 : q11EdgeS002G038082F03AtanShifted.hi = N3.frac (663518981602594301528394829196668313623812079946828722463460175002673997754393961208457894599774296738602495749096975392687239661018012858219510421612708261) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b3667ba20c4f39e2
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (663518981585428875936879998206878495288320729316616607937019567838855767705153351880642930033690513933520261330577094704807181990669549997261180037238832731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (663518981585428875936879998206878495288320729316616607937019567838855767705153351880642930033690513933520261330577094704807181990669549997261180037238832731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G038082F03AtanSeries.lo) = q11EdgeS002G038082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (663518981602594301528394829196668313623812079946828722463460175002673997754393961208457894599774296738602495749096975392687239661018012858219510421612708261 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (663518981602594301528394829196668313623812079946828722463460175002673997754393961208457894599774296738602495749096975392687239661018012858219510421612708261 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G038082F03AtanSeries.hi) = q11EdgeS002G038082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G038082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8b297df50ef06a2b : q11EdgeS002G038082F03AtanPositive.lo = N3.frac (552807587257897220017185306825085481858174551427574868614824317991986769859352572519885210389253263724600674467623805722282527086781293282754389147014892964223112054007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G038082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b96fb2babf7f30b6 : q11EdgeS002G038082F03AtanPositive.hi = N3.frac (552807587258224624529321437237124401556464948952639634639716433344250879208647168610590791797865989261193178039251706922644761959784777372340052996461836177671747106806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G038082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F03AtanPositive_exact : atanP q11EdgeS002G038082F03AtanMagnitude = q11EdgeS002G038082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G038082F03AtanMagnitude q11EdgeS002G038082F03AtanReduced q11EdgeS002G038082F03AtanShifted q11EdgeS002G038082F03AtanPositive
    q11EdgeS002G038082F03AtanReduced_exact q11EdgeS002G038082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F03AtanMagnitude = N3.frac (7417780976768784003309) (260886698525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt7 : (1 : Int) * 260886698525000000000 < (7417780976768784003309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7156894278243784003308 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G038082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G038082F03AtanShifted.lo = N3.frac (663518981585428875936879998206878495288320729316616607937019567838855767705153351880642930033690513933520261330577094704807181990669549997261180037238832731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6ab8a9d3c0ce3ff
  have hBridge24 : q11EdgeS002G038082F03AtanShifted.hi = N3.frac (663518981602594301528394829196668313623812079946828722463460175002673997754393961208457894599774296738602495749096975392687239661018012858219510421612708261) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b3667ba20c4f39e2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (663518981602594301528394829196668313623812079946828722463460175002673997754393961208457894599774296738602495749096975392687239661018012858219510421612708261 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (552807587257897220017185306825085481858174551427574868614824317991986769859352572519885210389253263724600674467623805722282527086781293282754389147014892964223112054007471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082F03AtanShifted.hi) = N3.frac (552807587257897220017185306825085481858174551427574868614824317991986769859352572519885210389253263724600674467623805722282527086781293282754389147014892964223112054007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (663518981585428875936879998206878495288320729316616607937019567838855767705153351880642930033690513933520261330577094704807181990669549997261180037238832731 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (552807587258224624529321437237124401556464948952639634639716433344250879208647168610590791797865989261193178039251706922644761959784777372340052996461836177671747106806097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082F03AtanShifted.lo) = N3.frac (552807587258224624529321437237124401556464948952639634639716433344250879208647168610590791797865989261193178039251706922644761959784777372340052996461836177671747106806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G038082F03AtanPositive.lo = N3.frac (552807587257897220017185306825085481858174551427574868614824317991986769859352572519885210389253263724600674467623805722282527086781293282754389147014892964223112054007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b297df50ef06a2b
  have hBridge46 : q11EdgeS002G038082F03AtanPositive.hi = N3.frac (552807587258224624529321437237124401556464948952639634639716433344250879208647168610590791797865989261193178039251706922644761959784777372340052996461836177671747106806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b96fb2babf7f30b6
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (552807587257897220017185306825085481858174551427574868614824317991986769859352572519885210389253263724600674467623805722282527086781293282754389147014892964223112054007471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (552807587257897220017185306825085481858174551427574868614824317991986769859352572519885210389253263724600674467623805722282527086781293282754389147014892964223112054007471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082F03AtanShifted.hi) = q11EdgeS002G038082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (552807587258224624529321437237124401556464948952639634639716433344250879208647168610590791797865989261193178039251706922644761959784777372340052996461836177671747106806097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (552807587258224624529321437237124401556464948952639634639716433344250879208647168610590791797865989261193178039251706922644761959784777372340052996461836177671747106806097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082F03AtanShifted.lo) = q11EdgeS002G038082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G038082F03AtanValue_exact : atanI q11EdgeS002G038082F03AtanArgument = q11EdgeS002G038082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G038082F03AtanArgument q11EdgeS002G038082F03AtanMagnitude q11EdgeS002G038082F03AtanPositive q11EdgeS002G038082F03AtanValue
    q11EdgeS002G038082F03AtanMagnitude_exact q11EdgeS002G038082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F03AtanArgument = N3.frac (7417780976768784003309) (260886698525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt7 : (0 : Int) * 260886698525000000000 ≤ (7417780976768784003309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7417780976768784003309 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G038082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082F03AtanPositive.lo = N3.frac (552807587257897220017185306825085481858174551427574868614824317991986769859352572519885210389253263724600674467623805722282527086781293282754389147014892964223112054007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b297df50ef06a2b
  have hBridge10 : q11EdgeS002G038082F03AtanPositive.hi = N3.frac (552807587258224624529321437237124401556464948952639634639716433344250879208647168610590791797865989261193178039251706922644761959784777372340052996461836177671747106806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b96fb2babf7f30b6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1688454439650 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (552807587257897220017185306825085481858174551427574868614824317991986769859352572519885210389253263724600674467623805722282527086781293282754389147014892964223112054007471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 70825169674207245748056602311467871278516920034024792036326669649509124278128749389333746882209534558298547819563560277743442081527046690069780735683665742201263275114496 rfl
  have hInt13 : (552807587257897220017185306825085481858174551427574868614824317991986769859352572519885210389253263724600674467623805722282527086781293282754389147014892964223112054007471 : Int) * 1099511627776 < ((1688454439650 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 289159888755191461612158558561577059902143824507014889219227186981082542858220287047963375453777654794391126708087668722769720323525217787682132167791534257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G038082F03AtanPositive.lo) = N3.frac (1688454439650) 1099511627776 := root129_rdn_cert (1688454439650 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1688454439652 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (552807587258224624529321437237124401556464948952639634639716433344250879208647168610590791797865989261193178039251706922644761959784777372340052996461836177671747106806097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 70825179324812434630571625970248727231938827346695796536643330724678962193919671904297465272968999645296332280697517330523709136125450711284597798553407210190240871350271 rfl
  have hInt17 : (552807587258224624529321437237124401556464948952639634639716433344250879208647168610590791797865989261193178039251706922644761959784777372340052996461836177671747106806097 : Int) * 1099511627776 ≤ (1688454439652 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 289159879104586272729643534902796203948721917194343884718910525905912704942429364532999657063018189707393342246953711669989453268926813766467315104921792789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G038082F03AtanPositive.hi) = N3.frac (1688454439652) 1099511627776 := root129_rup_cert (1688454439652 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G038082F03AtanValue.lo = N3.frac (844227219825) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G038082F03AtanValue.hi = N3.frac (422113609913) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1688454439650 : Int) * 549755813888 = (844227219825 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G038082F03AtanPositive.lo) = q11EdgeS002G038082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1688454439652 : Int) * 274877906944 = (422113609913 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G038082F03AtanPositive.hi) = q11EdgeS002G038082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G038082F03 : EV := ⟨⟨((5352108264167 : Rat) / 1099511627776), ((5352108264171 : Rat) / 1099511627776)⟩, ⟨((3899049446963 : Rat) / 2199023255552), ((974762361741 : Rat) / 549755813888)⟩, ⟨((844227219825 : Rat) / 549755813888), ((422113609913 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G038082F03AtU_exact : edge q11EdgeS002G038082F03U q11EdgeS002G038082Y = q11EdgeS002G038082F03 := by
  refine q11Edge082_exact q11EdgeS002G038082F03U q11EdgeS002G038082Y q11EdgeS002G038082F03LogArgument q11EdgeS002G038082F03AtanArgument q11EdgeS002G038082F03LogValue q11EdgeS002G038082F03AtanValue q11EdgeS002G038082F03
    q11EdgeS002G038082F03LogArgument_exact q11EdgeS002G038082F03AtanArgument_exact q11EdgeS002G038082F03LogValue_exact q11EdgeS002G038082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F03U = N3.frac (7417780976768784003309) (1260383001005667205000) := rfl
  have hBridge5 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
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
  have hInt17 : 0 < (1260383001005667205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260383001005667204999 rfl
  have hInt18 : (0 : Int) * 1260383001005667205000 ≤ (7417780976768784003309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7417780976768784003309 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G038082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252076600201133441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252076600201133440 rfl
  have hInt22 : (0 : Int) * 252076600201133441 ≤ (52177339705000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52177339705000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G038082F03LogValue.lo = N3.frac (3899049446963) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G038082F03LogValue.hi = N3.frac (974762361741) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3899049446963 : Int) * (2199023255552 : Int) = (3899049446963 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F03LogValue.lo) = N3.frac (3899049446963) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (974762361741 : Int) * (549755813888 : Int) = (974762361741 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F03LogValue.hi) = N3.frac (974762361741) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G038082F03AtanValue.lo = N3.frac (844227219825) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G038082F03AtanValue.hi = N3.frac (422113609913) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3899049446963 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1700026191411 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F03LogValue.lo) - (1 : Rat)) = N3.frac (1700026191411) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7417780976768784003309 : Int) * (1700026191411 : Int) * (2771611530113881987140980572160000 : Int) = (12610421942657203338299100891378999 : Int) * 1260383001005667205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F03LogValue.lo) - (1 : Rat))) = N3.frac (12610421942657203338299100891378999) (2771611530113881987140980572160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2165321507901470302453891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52177339705000000 : Int) * (844227219825 : Int) * (2165321507901470302453891072 : Int) = (688273913078386494556640625 : Int) * 252076600201133441 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G038082Y * q11EdgeS002G038082F03AtanValue.lo) = N3.frac (688273913078386494556640625) (2165321507901470302453891072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2165321507901470302453891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12610421942657203338299100891378999 : Int) * 2165321507901470302453891072 + (688273913078386494556640625 : Int) * 2771611530113881987140980572160000) * (2771611530113881987140980572160000 : Int) = (13491412551397538051331600891378999 : Int) * 2771611530113881987140980572160000 * 2165321507901470302453891072 := rfl
  have hBridge57 : ((q11EdgeS002G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F03AtanValue.lo)) = N3.frac (13491412551397538051331600891378999) (2771611530113881987140980572160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((974762361741 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (425006547853 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F03LogValue.hi) - (1 : Rat)) = N3.frac (425006547853) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (692902882528470496785245143040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7417780976768784003309 : Int) * (425006547853 : Int) * (692902882528470496785245143040000 : Int) = (3152605485666155279818967418845577 : Int) * 1260383001005667205000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F03LogValue.hi) - (1 : Rat))) = N3.frac (3152605485666155279818967418845577) (692902882528470496785245143040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1082660753950735151226945536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52177339705000000 : Int) * (422113609913 : Int) * (1082660753950735151226945536 : Int) = (344136956539600882744765625 : Int) * 252076600201133441 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G038082Y * q11EdgeS002G038082F03AtanValue.hi) = N3.frac (344136956539600882744765625) (1082660753950735151226945536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (692902882528470496785245143040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1082660753950735151226945536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (692902882528470496785245143040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3152605485666155279818967418845577 : Int) * 1082660753950735151226945536 + (344136956539600882744765625 : Int) * 692902882528470496785245143040000) * (692902882528470496785245143040000 : Int) = (3372853137851499844775617418845577 : Int) * 692902882528470496785245143040000 * 1082660753950735151226945536 := rfl
  have hBridge77 : ((q11EdgeS002G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F03AtanValue.hi)) = N3.frac (3372853137851499844775617418845577) (692902882528470496785245143040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2771611530113881987140980572160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5352108264167 : Int) * 2771611530113881987140980572160000 ≤ (13491412551397538051331600891378999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1612556471505395254567670040756224 rfl
  have hInt80 : (13491412551397538051331600891378999 : Int) * 1099511627776 < ((5352108264167 : Int)+1) * 2771611530113881987140980572160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1159055058608486732573310531403775 rfl
  have hBridge81 : (rdn ((q11EdgeS002G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F03AtanValue.lo))) = N3.frac (5352108264167) 1099511627776 := root129_rdn_cert (5352108264167 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (692902882528470496785245143040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5352108264171 : Int)-1) * 692902882528470496785245143040000 < (3372853137851499844775617418845577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 650262537914489886582189171146751 rfl
  have hInt84 : (3372853137851499844775617418845577 : Int) * 1099511627776 ≤ (5352108264171 : Int) * 692902882528470496785245143040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42640344613980610203055971893248 rfl
  have hBridge85 : (rup ((q11EdgeS002G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F03AtanValue.hi))) = N3.frac (5352108264171) 1099511627776 := root129_rup_cert (5352108264171 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G038082F03.g.lo = N3.frac (5352108264167) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5352108264167 : Int) * 1099511627776 = (5352108264167 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F03AtanValue.lo))) = q11EdgeS002G038082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G038082F03.g.hi = N3.frac (5352108264171) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5352108264171 : Int) * 1099511627776 = (5352108264171 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F03AtanValue.hi))) = q11EdgeS002G038082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G038082F03.l.lo = N3.frac (3899049446963) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3899049446963 : Int) * 2199023255552 = (3899049446963 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F03LogValue.lo) = q11EdgeS002G038082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G038082F03.l.hi = N3.frac (974762361741) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (974762361741 : Int) * 549755813888 = (974762361741 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F03LogValue.hi) = q11EdgeS002G038082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G038082F03.a.lo = N3.frac (844227219825) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (844227219825 : Int) * 549755813888 = (844227219825 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G038082F03AtanValue.lo = q11EdgeS002G038082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G038082F03.a.hi = N3.frac (422113609913) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (422113609913 : Int) * 274877906944 = (422113609913 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G038082F03AtanValue.hi = q11EdgeS002G038082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G038082F03_exact : edge (q11EdgeS002G038082X + frequencyEdge 3) q11EdgeS002G038082Y = q11EdgeS002G038082F03 := by
  rw [q11EdgeS002G038082F03U_exact]
  exact q11EdgeS002G038082F03AtU_exact

end Li2Lean.P0.Q11Data
end
