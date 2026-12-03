/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G016.Coordinates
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
def q11EdgeS001G016082F03U : Rat := ((461929573074817591581 : Rat) / 78271896254945845000)
def q11EdgeS001G016082F03LogArgument : Rat := ((213439113188158362907248684335981322079561 : Rat) / 6126489743345005395941623882764025000000)
def q11EdgeS001G016082F03AtanArgument : Rat := ((461929573074817591581 : Rat) / 7757751418750000000)
theorem q11EdgeS001G016082F03U_exact : q11EdgeS001G016082X + frequencyEdge 3 = q11EdgeS001G016082F03U := by
  have hBridge1 : q11EdgeS001G016082X = N3.frac (187977936182507134081) (78271896254945845000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187977936182507134081 : Int) * 2 + (7 : Int) * 78271896254945845000) * (78271896254945845000 : Int) = (461929573074817591581 : Int) * 78271896254945845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G016082X + frequencyEdge 3) = N3.frac (461929573074817591581) (78271896254945845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G016082F03U = N3.frac (461929573074817591581) (78271896254945845000) := rfl
  have hInt9 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (461929573074817591581 : Int) * 78271896254945845000 = (461929573074817591581 : Int) * 78271896254945845000 := rfl
  have hBridge12 : (q11EdgeS001G016082X + frequencyEdge 3) = q11EdgeS001G016082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G016082F03LogArgument_exact : q11EdgeS001G016082F03U ^ 2 + q11EdgeS001G016082Y ^ 2 = q11EdgeS001G016082F03LogArgument := by
  have hBridge1 : q11EdgeS001G016082F03U = N3.frac (461929573074817591581) (78271896254945845000) := rfl
  have hInt2 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461929573074817591581 : Int) * (461929573074817591581 : Int) * (6126489743345005395941623882764025000000 : Int) = (213378930481083245269397121835981322079561 : Int) * 78271896254945845000 * 78271896254945845000 := rfl
  have hBridge6 : (q11EdgeS001G016082F03U * q11EdgeS001G016082F03U) = N3.frac (213378930481083245269397121835981322079561) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F03U ^ 2) = (q11EdgeS001G016082F03U * q11EdgeS001G016082F03U) := pow_two q11EdgeS001G016082F03U
  have hBridge8 : (q11EdgeS001G016082F03U ^ 2) = N3.frac (213378930481083245269397121835981322079561) (6126489743345005395941623882764025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
  have hInt10 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245059589733800215837664955310561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1551550283750000 : Int) * (1551550283750000 : Int) * (245059589733800215837664955310561 : Int) = (2407308283004705514062500000000 : Int) * 15654379250989169 * 15654379250989169 := rfl
  have hBridge14 : (q11EdgeS001G016082Y * q11EdgeS001G016082Y) = N3.frac (2407308283004705514062500000000) (245059589733800215837664955310561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G016082Y ^ 2) = (q11EdgeS001G016082Y * q11EdgeS001G016082Y) := pow_two q11EdgeS001G016082Y
  have hBridge16 : (q11EdgeS001G016082Y ^ 2) = N3.frac (2407308283004705514062500000000) (245059589733800215837664955310561) := hBridge15.trans hBridge14
  have hInt17 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245059589733800215837664955310561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((213378930481083245269397121835981322079561 : Int) * 245059589733800215837664955310561 + (2407308283004705514062500000000 : Int) * 6126489743345005395941623882764025000000) * (6126489743345005395941623882764025000000 : Int) = (213439113188158362907248684335981322079561 : Int) * 6126489743345005395941623882764025000000 * 245059589733800215837664955310561 := rfl
  have hBridge21 : ((q11EdgeS001G016082F03U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = N3.frac (213439113188158362907248684335981322079561) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G016082F03LogArgument = N3.frac (213439113188158362907248684335981322079561) (6126489743345005395941623882764025000000) := rfl
  have hInt23 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213439113188158362907248684335981322079561 : Int) * 6126489743345005395941623882764025000000 = (213439113188158362907248684335981322079561 : Int) * 6126489743345005395941623882764025000000 := rfl
  have hBridge26 : ((q11EdgeS001G016082F03U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = q11EdgeS001G016082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G016082F03AtanArgument_exact : q11EdgeS001G016082F03U / q11EdgeS001G016082Y = q11EdgeS001G016082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G016082F03U = N3.frac (461929573074817591581) (78271896254945845000) := rfl
  have hBridge2 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1551550283750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (461929573074817591581 : Int) * 15654379250989169 * (7757751418750000000 : Int) = (461929573074817591581 : Int) * 78271896254945845000 * (1551550283750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G016082F03U / q11EdgeS001G016082Y) = N3.frac (461929573074817591581) (7757751418750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G016082F03AtanArgument = N3.frac (461929573074817591581) (7757751418750000000) := rfl
  have hInt10 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (461929573074817591581 : Int) * 7757751418750000000 = (461929573074817591581 : Int) * 7757751418750000000 := rfl
  have hBridge13 : (q11EdgeS001G016082F03U / q11EdgeS001G016082Y) = q11EdgeS001G016082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G016082F03LogK : Int := 5
def q11EdgeS001G016082F03LogDown : Rat := ((598524799181 : Rat) / 549755813888)
def q11EdgeS001G016082F03LogUp : Rat := ((1197049598363 : Rat) / 1099511627776)
def q11EdgeS001G016082F03LogY : Rat := ((48768985293 : Rat) / 1148280613069)
theorem q11EdgeS001G016082F03LogK_exact : logRed q11EdgeS001G016082F03LogArgument = q11EdgeS001G016082F03LogK := by
  have hBridge1 : q11EdgeS001G016082F03LogArgument = N3.frac (213439113188158362907248684335981322079561) (6126489743345005395941623882764025000000) := rfl
  have hInt2 : (6126489743345005395941623882764025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-924598568766529686821765061841211741959 : Int) * 213439113188158362907248684335981322079561 + (32211838563336887214200798091912689529008 : Int) * 6126489743345005395941623882764025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G016082F03LogArgument.num = (213439113188158362907248684335981322079561 : Int) ∧ q11EdgeS001G016082F03LogArgument.den = (6126489743345005395941623882764025000000 : Nat) := N3.canonical hInt2 (-924598568766529686821765061841211741959) (32211838563336887214200798091912689529008) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 213439113188158362907248684335981322079561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (213439113188158362907248684335981322079561 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 213439113188158362907248684335981322079561 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6126489743345005395941623882764025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6126489743345005395941623882764025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6126489743345005395941623882764025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (196047671787040172670131964248448800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213439113188158362907248684335981322079561 : Int) * 1 * (196047671787040172670131964248448800000000 : Int) = (213439113188158362907248684335981322079561 : Int) * 6126489743345005395941623882764025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G016082F03LogArgument / pow2z (5 : Int)) = N3.frac (213439113188158362907248684335981322079561) (196047671787040172670131964248448800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (196047671787040172670131964248448800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196047671787040172670131964248448799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (213439113188158362907248684335981322079561 : Int) * 3 ≤ (4 : Int) * 196047671787040172670131964248448800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143873347583685601958781803985851233761317 rfl
  have hBridge42 : (q11EdgeS001G016082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (196047671787040172670131964248448800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196047671787040172670131964248448799999999 rfl
  have hInt45 : (2 : Int) * 196047671787040172670131964248448800000000 ≤ (213439113188158362907248684335981322079561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 248221995990394743381482124511046366238683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G016082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G016082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G016082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 213439113188158362907248684335981322079561 : Int) - (Nat.log2 6126489743345005395941623882764025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G016082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G016082F03LogDown_exact : rdn (q11EdgeS001G016082F03LogArgument / pow2z q11EdgeS001G016082F03LogK) = q11EdgeS001G016082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G016082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G016082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F03LogArgument = N3.frac (213439113188158362907248684335981322079561) (6126489743345005395941623882764025000000) := rfl
  have hInt10 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196047671787040172670131964248448800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213439113188158362907248684335981322079561 : Int) * 1 * (196047671787040172670131964248448800000000 : Int) = (213439113188158362907248684335981322079561 : Int) * 6126489743345005395941623882764025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F03LogArgument / pow2z q11EdgeS001G016082F03LogK) = N3.frac (213439113188158362907248684335981322079561) (196047671787040172670131964248448800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196047671787040172670131964248448800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1197049598362 : Int) * 196047671787040172670131964248448800000000 ≤ (213439113188158362907248684335981322079561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96273076275743706745437904509778889486336 rfl
  have hInt18 : (213439113188158362907248684335981322079561 : Int) * 1099511627776 < ((1197049598362 : Int)+1) * 196047671787040172670131964248448800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99774595511296465924694059738669910513663 rfl
  have hBridge19 : (rdn (q11EdgeS001G016082F03LogArgument / pow2z q11EdgeS001G016082F03LogK)) = N3.frac (1197049598362) 1099511627776 := root129_rdn_cert (1197049598362 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082F03LogDown = N3.frac (598524799181) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197049598362 : Int) * 549755813888 = (598524799181 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G016082F03LogArgument / pow2z q11EdgeS001G016082F03LogK)) = q11EdgeS001G016082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082F03LogUp_exact : rup (q11EdgeS001G016082F03LogArgument / pow2z q11EdgeS001G016082F03LogK) = q11EdgeS001G016082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G016082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G016082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F03LogArgument = N3.frac (213439113188158362907248684335981322079561) (6126489743345005395941623882764025000000) := rfl
  have hInt10 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196047671787040172670131964248448800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213439113188158362907248684335981322079561 : Int) * 1 * (196047671787040172670131964248448800000000 : Int) = (213439113188158362907248684335981322079561 : Int) * 6126489743345005395941623882764025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F03LogArgument / pow2z q11EdgeS001G016082F03LogK) = N3.frac (213439113188158362907248684335981322079561) (196047671787040172670131964248448800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196047671787040172670131964248448800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1197049598363 : Int)-1) * 196047671787040172670131964248448800000000 < (213439113188158362907248684335981322079561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96273076275743706745437904509778889486335 rfl
  have hInt18 : (213439113188158362907248684335981322079561 : Int) * 1099511627776 ≤ (1197049598363 : Int) * 196047671787040172670131964248448800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99774595511296465924694059738669910513664 rfl
  have hBridge19 : (rup (q11EdgeS001G016082F03LogArgument / pow2z q11EdgeS001G016082F03LogK)) = N3.frac (1197049598363) 1099511627776 := root129_rup_cert (1197049598363 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082F03LogUp = N3.frac (1197049598363) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197049598363 : Int) * 1099511627776 = (1197049598363 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G016082F03LogArgument / pow2z q11EdgeS001G016082F03LogK)) = q11EdgeS001G016082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082F03LogY_exact : logCoordinate q11EdgeS001G016082F03LogDown = q11EdgeS001G016082F03LogY := by
  have hBridge1 : q11EdgeS001G016082F03LogDown = N3.frac (598524799181) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((598524799181 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (48768985293 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G016082F03LogDown - (1 : Rat)) = N3.frac (48768985293) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((598524799181 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1148280613069 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G016082F03LogDown + (1 : Rat)) = N3.frac (1148280613069) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48768985293 : Int) * 549755813888 * (1148280613069 : Int) = (48768985293 : Int) * 549755813888 * (1148280613069 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G016082F03LogDown - (1 : Rat)) / (q11EdgeS001G016082F03LogDown + (1 : Rat))) = N3.frac (48768985293) (1148280613069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G016082F03LogDown = ((q11EdgeS001G016082F03LogDown - (1 : Rat)) / (q11EdgeS001G016082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G016082F03LogDown = N3.frac (48768985293) (1148280613069) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G016082F03LogY = N3.frac (48768985293) (1148280613069) := rfl
  have hInt23 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48768985293 : Int) * 1148280613069 = (48768985293 : Int) * 1148280613069 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G016082F03LogDown = q11EdgeS001G016082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G016082F03LogH0 : Rat := ((219333186133859906439111707946295424787535193281848211187116531081143726465553870423585239347314375529786771436529524758836 : Rat) / 219201243995890944004852815557675178287698293418386436218745716949390733566347550562777557290317460910392283853351894139055)
def q11EdgeS001G016082F03LogH1 : Rat := ((166424527495052235379608099807315513129092892653664500514962934789825560161931019360986294293071607 : Rat) / 498733113452629424156219285820253631330933972109426767519455000284901788025318345877283266275965765)
def q11EdgeS001G016082F03LogH2 : Rat := ((25248807222299156096464091922459168648826760628168082652381069700491174816 : Rat) / 126081359920879124514692517909696107100949433720555450942405924560113179455)
def q11EdgeS001G016082F03LogH3 : Rat := ((19151138018907903371003621655428628197583180937255 : Rat) / 133869874169151604438157165416986658844630276604317)
def q11EdgeS001G016082F03LogH4 : Rat := ((14525437755189883082249012 : Rat) / 130536288268661730866277339)
def q11EdgeS001G016082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082F03LogP1 : Rat := ((2378413926508850295849 : Rat) / 1318548366350118493598761)
def q11EdgeS001G016082F03LogP2 : Rat := ((5656852805811246736051891809933614826630801 : Rat) / 1738569794404566291404638511908917647332860735121)
def q11EdgeS001G016082F03LogP3 : Rat := ((13454337493552134188259164387482995400879632740515821932745845049 : Rat) / 2292388362197802263903500325630838310926353340373735471680107719274785081)
def q11EdgeS001G016082F03LogP4 : Rat := ((31999983666614574774422598887913839610502318242002682783028895922522878608109161901601 : Rat) / 3022624930015935903977086580728809886854145285511677378905787880514556291062535429559292522884641)
def q11EdgeS001G016082F03LogP5 : Rat := ((76109206800731847073975011962346661100015545238288658425459777234928983901625923757163920459643108276754249 : Rat) / 3985477163561653527360960282866821423412696243970662476704467580898013337569955464777773768914862925643496070060943529801)
def q11EdgeS001G016082F03LogP6 : Rat := ((181019197390402724469829643800570296225352864160268983579972994170669383092500159741500220301932268274436267612851914173117812401 : Rat) / 5255044403139922259538399410684038092420965952536843348905966891984581929904482918425472609542186939634417894183382751159766172383787318740176561)
theorem q11EdgeS001G016082F03LogH6_exact : hsum (q11EdgeS001G016082F03LogY ^ 2) 6 0 = q11EdgeS001G016082F03LogH6 := by
  have hBridge1 : q11EdgeS001G016082F03LogY = N3.frac (48768985293) (1148280613069) := rfl
  have hInt2 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48768985293 : Int) * (48768985293 : Int) * (1318548366350118493598761 : Int) = (2378413926508850295849 : Int) * 1148280613069 * 1148280613069 := rfl
  have hBridge6 : (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) = N3.frac (2378413926508850295849) (1318548366350118493598761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F03LogY ^ 2) = (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) := pow_two q11EdgeS001G016082F03LogY
  have hBridge8 : (q11EdgeS001G016082F03LogY ^ 2) = N3.frac (2378413926508850295849) (1318548366350118493598761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G016082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G016082F03LogH5_exact : hsum (q11EdgeS001G016082F03LogY ^ 2) 5 1 = q11EdgeS001G016082F03LogH5 := by
  have hBridge1 : q11EdgeS001G016082F03LogY = N3.frac (48768985293) (1148280613069) := rfl
  have hInt2 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48768985293 : Int) * (48768985293 : Int) * (1318548366350118493598761 : Int) = (2378413926508850295849 : Int) * 1148280613069 * 1148280613069 := rfl
  have hBridge6 : (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) = N3.frac (2378413926508850295849) (1318548366350118493598761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F03LogY ^ 2) = (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) := pow_two q11EdgeS001G016082F03LogY
  have hBridge8 : (q11EdgeS001G016082F03LogY ^ 2) = N3.frac (2378413926508850295849) (1318548366350118493598761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2378413926508850295849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1318548366350118493598761 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G016082F03LogY ^ 2) * q11EdgeS001G016082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082F03LogY ^ 2) * q11EdgeS001G016082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082F03LogY ^ 2) * q11EdgeS001G016082F03LogH6)) = q11EdgeS001G016082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082F03LogY ^ 2) 5 0 q11EdgeS001G016082F03LogH6 q11EdgeS001G016082F03LogH5 q11EdgeS001G016082F03LogH6_exact hBridge32
theorem q11EdgeS001G016082F03LogH4_exact : hsum (q11EdgeS001G016082F03LogY ^ 2) 4 2 = q11EdgeS001G016082F03LogH4 := by
  have hBridge1 : q11EdgeS001G016082F03LogY = N3.frac (48768985293) (1148280613069) := rfl
  have hInt2 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48768985293 : Int) * (48768985293 : Int) * (1318548366350118493598761 : Int) = (2378413926508850295849 : Int) * 1148280613069 * 1148280613069 := rfl
  have hBridge6 : (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) = N3.frac (2378413926508850295849) (1318548366350118493598761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F03LogY ^ 2) = (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) := pow_two q11EdgeS001G016082F03LogY
  have hBridge8 : (q11EdgeS001G016082F03LogY ^ 2) = N3.frac (2378413926508850295849) (1318548366350118493598761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F03LogH4 = N3.frac (14525437755189883082249012) (130536288268661730866277339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14504032029851303429586371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2378413926508850295849 : Int) * (1 : Int) * (14504032029851303429586371 : Int) = (2378413926508850295849 : Int) * 1318548366350118493598761 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G016082F03LogY ^ 2) * q11EdgeS001G016082F03LogH5) = N3.frac (2378413926508850295849) (14504032029851303429586371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14504032029851303429586371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130536288268661730866277339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14504032029851303429586371 + (2378413926508850295849 : Int) * 9) * (130536288268661730866277339 : Int) = (14525437755189883082249012 : Int) * 9 * 14504032029851303429586371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082F03LogY ^ 2) * q11EdgeS001G016082F03LogH5)) = N3.frac (14525437755189883082249012) (130536288268661730866277339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130536288268661730866277339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130536288268661730866277339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14525437755189883082249012 : Int) * 130536288268661730866277339 = (14525437755189883082249012 : Int) * 130536288268661730866277339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082F03LogY ^ 2) * q11EdgeS001G016082F03LogH5)) = q11EdgeS001G016082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082F03LogY ^ 2) 4 1 q11EdgeS001G016082F03LogH5 q11EdgeS001G016082F03LogH4 q11EdgeS001G016082F03LogH5_exact hBridge32
theorem q11EdgeS001G016082F03LogH3_exact : hsum (q11EdgeS001G016082F03LogY ^ 2) 3 3 = q11EdgeS001G016082F03LogH3 := by
  have hBridge1 : q11EdgeS001G016082F03LogY = N3.frac (48768985293) (1148280613069) := rfl
  have hInt2 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48768985293 : Int) * (48768985293 : Int) * (1318548366350118493598761 : Int) = (2378413926508850295849 : Int) * 1148280613069 * 1148280613069 := rfl
  have hBridge6 : (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) = N3.frac (2378413926508850295849) (1318548366350118493598761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F03LogY ^ 2) = (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) := pow_two q11EdgeS001G016082F03LogY
  have hBridge8 : (q11EdgeS001G016082F03LogY ^ 2) = N3.frac (2378413926508850295849) (1318548366350118493598761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F03LogH3 = N3.frac (19151138018907903371003621655428628197583180937255) (133869874169151604438157165416986658844630276604317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082F03LogH4 = N3.frac (14525437755189883082249012) (130536288268661730866277339) := rfl
  have hInt19 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130536288268661730866277339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19124267738450229205451023630998094120661468086331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2378413926508850295849 : Int) * (14525437755189883082249012 : Int) * (19124267738450229205451023630998094120661468086331 : Int) = (3838611493953452221799717775790582417387550132 : Int) * 1318548366350118493598761 * 130536288268661730866277339 := rfl
  have hBridge23 : ((q11EdgeS001G016082F03LogY ^ 2) * q11EdgeS001G016082F03LogH4) = N3.frac (3838611493953452221799717775790582417387550132) (19124267738450229205451023630998094120661468086331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19124267738450229205451023630998094120661468086331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (133869874169151604438157165416986658844630276604317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19124267738450229205451023630998094120661468086331 + (3838611493953452221799717775790582417387550132 : Int) * 7) * (133869874169151604438157165416986658844630276604317 : Int) = (19151138018907903371003621655428628197583180937255 : Int) * 7 * 19124267738450229205451023630998094120661468086331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082F03LogY ^ 2) * q11EdgeS001G016082F03LogH4)) = N3.frac (19151138018907903371003621655428628197583180937255) (133869874169151604438157165416986658844630276604317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (133869874169151604438157165416986658844630276604317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (133869874169151604438157165416986658844630276604317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19151138018907903371003621655428628197583180937255 : Int) * 133869874169151604438157165416986658844630276604317 = (19151138018907903371003621655428628197583180937255 : Int) * 133869874169151604438157165416986658844630276604317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082F03LogY ^ 2) * q11EdgeS001G016082F03LogH4)) = q11EdgeS001G016082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082F03LogY ^ 2) 3 2 q11EdgeS001G016082F03LogH4 q11EdgeS001G016082F03LogH3 q11EdgeS001G016082F03LogH4_exact hBridge32
theorem q11EdgeS001G016082F03LogH2_exact : hsum (q11EdgeS001G016082F03LogY ^ 2) 2 4 = q11EdgeS001G016082F03LogH2 := by
  have hBridge1 : q11EdgeS001G016082F03LogY = N3.frac (48768985293) (1148280613069) := rfl
  have hInt2 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48768985293 : Int) * (48768985293 : Int) * (1318548366350118493598761 : Int) = (2378413926508850295849 : Int) * 1148280613069 * 1148280613069 := rfl
  have hBridge6 : (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) = N3.frac (2378413926508850295849) (1318548366350118493598761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F03LogY ^ 2) = (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) := pow_two q11EdgeS001G016082F03LogY
  have hBridge8 : (q11EdgeS001G016082F03LogY ^ 2) = N3.frac (2378413926508850295849) (1318548366350118493598761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F03LogH2 = N3.frac (25248807222299156096464091922459168648826760628168082652381069700491174816) (126081359920879124514692517909696107100949433720555450942405924560113179455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082F03LogH3 = N3.frac (19151138018907903371003621655428628197583180937255) (133869874169151604438157165416986658844630276604317) := rfl
  have hInt19 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (133869874169151604438157165416986658844630276604317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25216271984175824902938503581939221420189886744111090188481184912022635891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2378413926508850295849 : Int) * (19151138018907903371003621655428628197583180937255 : Int) * (25216271984175824902938503581939221420189886744111090188481184912022635891 : Int) = (6507047624666238705117668103989445727374776811398492779976957693707785 : Int) * 1318548366350118493598761 * 133869874169151604438157165416986658844630276604317 := rfl
  have hBridge23 : ((q11EdgeS001G016082F03LogY ^ 2) * q11EdgeS001G016082F03LogH3) = N3.frac (6507047624666238705117668103989445727374776811398492779976957693707785) (25216271984175824902938503581939221420189886744111090188481184912022635891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25216271984175824902938503581939221420189886744111090188481184912022635891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126081359920879124514692517909696107100949433720555450942405924560113179455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25216271984175824902938503581939221420189886744111090188481184912022635891 + (6507047624666238705117668103989445727374776811398492779976957693707785 : Int) * 5) * (126081359920879124514692517909696107100949433720555450942405924560113179455 : Int) = (25248807222299156096464091922459168648826760628168082652381069700491174816 : Int) * 5 * 25216271984175824902938503581939221420189886744111090188481184912022635891 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082F03LogY ^ 2) * q11EdgeS001G016082F03LogH3)) = N3.frac (25248807222299156096464091922459168648826760628168082652381069700491174816) (126081359920879124514692517909696107100949433720555450942405924560113179455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126081359920879124514692517909696107100949433720555450942405924560113179455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126081359920879124514692517909696107100949433720555450942405924560113179455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25248807222299156096464091922459168648826760628168082652381069700491174816 : Int) * 126081359920879124514692517909696107100949433720555450942405924560113179455 = (25248807222299156096464091922459168648826760628168082652381069700491174816 : Int) * 126081359920879124514692517909696107100949433720555450942405924560113179455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082F03LogY ^ 2) * q11EdgeS001G016082F03LogH3)) = q11EdgeS001G016082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082F03LogY ^ 2) 2 3 q11EdgeS001G016082F03LogH3 q11EdgeS001G016082F03LogH2 q11EdgeS001G016082F03LogH3_exact hBridge32
theorem q11EdgeS001G016082F03LogH1_exact : hsum (q11EdgeS001G016082F03LogY ^ 2) 1 5 = q11EdgeS001G016082F03LogH1 := by
  have hBridge1 : q11EdgeS001G016082F03LogY = N3.frac (48768985293) (1148280613069) := rfl
  have hInt2 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48768985293 : Int) * (48768985293 : Int) * (1318548366350118493598761 : Int) = (2378413926508850295849 : Int) * 1148280613069 * 1148280613069 := rfl
  have hBridge6 : (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) = N3.frac (2378413926508850295849) (1318548366350118493598761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F03LogY ^ 2) = (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) := pow_two q11EdgeS001G016082F03LogY
  have hBridge8 : (q11EdgeS001G016082F03LogY ^ 2) = N3.frac (2378413926508850295849) (1318548366350118493598761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F03LogH1 = N3.frac (166424527495052235379608099807315513129092892653664500514962934789825560161931019360986294293071607) (498733113452629424156219285820253631330933972109426767519455000284901788025318345877283266275965765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082F03LogH2 = N3.frac (25248807222299156096464091922459168648826760628168082652381069700491174816) (126081359920879124514692517909696107100949433720555450942405924560113179455) := rfl
  have hInt19 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126081359920879124514692517909696107100949433720555450942405924560113179455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166244371150876474718739761940084543776977990703142255839818333428300596008439448625761088758655255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2378413926508850295849 : Int) * (25248807222299156096464091922459168648826760628168082652381069700491174816 : Int) * (166244371150876474718739761940084543776977990703142255839818333428300596008439448625761088758655255 : Int) = (60052114725253553622779289076989784038300650174081558381533787174988051163856911741735178138784 : Int) * 1318548366350118493598761 * 126081359920879124514692517909696107100949433720555450942405924560113179455 := rfl
  have hBridge23 : ((q11EdgeS001G016082F03LogY ^ 2) * q11EdgeS001G016082F03LogH2) = N3.frac (60052114725253553622779289076989784038300650174081558381533787174988051163856911741735178138784) (166244371150876474718739761940084543776977990703142255839818333428300596008439448625761088758655255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166244371150876474718739761940084543776977990703142255839818333428300596008439448625761088758655255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (498733113452629424156219285820253631330933972109426767519455000284901788025318345877283266275965765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 166244371150876474718739761940084543776977990703142255839818333428300596008439448625761088758655255 + (60052114725253553622779289076989784038300650174081558381533787174988051163856911741735178138784 : Int) * 3) * (498733113452629424156219285820253631330933972109426767519455000284901788025318345877283266275965765 : Int) = (166424527495052235379608099807315513129092892653664500514962934789825560161931019360986294293071607 : Int) * 3 * 166244371150876474718739761940084543776977990703142255839818333428300596008439448625761088758655255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082F03LogY ^ 2) * q11EdgeS001G016082F03LogH2)) = N3.frac (166424527495052235379608099807315513129092892653664500514962934789825560161931019360986294293071607) (498733113452629424156219285820253631330933972109426767519455000284901788025318345877283266275965765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (498733113452629424156219285820253631330933972109426767519455000284901788025318345877283266275965765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (498733113452629424156219285820253631330933972109426767519455000284901788025318345877283266275965765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (166424527495052235379608099807315513129092892653664500514962934789825560161931019360986294293071607 : Int) * 498733113452629424156219285820253631330933972109426767519455000284901788025318345877283266275965765 = (166424527495052235379608099807315513129092892653664500514962934789825560161931019360986294293071607 : Int) * 498733113452629424156219285820253631330933972109426767519455000284901788025318345877283266275965765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082F03LogY ^ 2) * q11EdgeS001G016082F03LogH2)) = q11EdgeS001G016082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082F03LogY ^ 2) 1 4 q11EdgeS001G016082F03LogH2 q11EdgeS001G016082F03LogH1 q11EdgeS001G016082F03LogH2_exact hBridge32
theorem q11EdgeS001G016082F03LogH0_exact : hsum (q11EdgeS001G016082F03LogY ^ 2) 0 6 = q11EdgeS001G016082F03LogH0 := by
  have hBridge1 : q11EdgeS001G016082F03LogY = N3.frac (48768985293) (1148280613069) := rfl
  have hInt2 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48768985293 : Int) * (48768985293 : Int) * (1318548366350118493598761 : Int) = (2378413926508850295849 : Int) * 1148280613069 * 1148280613069 := rfl
  have hBridge6 : (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) = N3.frac (2378413926508850295849) (1318548366350118493598761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F03LogY ^ 2) = (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) := pow_two q11EdgeS001G016082F03LogY
  have hBridge8 : (q11EdgeS001G016082F03LogY ^ 2) = N3.frac (2378413926508850295849) (1318548366350118493598761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082F03LogH0 = N3.frac (219333186133859906439111707946295424787535193281848211187116531081143726465553870423585239347314375529786771436529524758836) (219201243995890944004852815557675178287698293418386436218745716949390733566347550562777557290317460910392283853351894139055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082F03LogH1 = N3.frac (166424527495052235379608099807315513129092892653664500514962934789825560161931019360986294293071607) (498733113452629424156219285820253631330933972109426767519455000284901788025318345877283266275965765) := rfl
  have hInt19 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (498733113452629424156219285820253631330933972109426767519455000284901788025318345877283266275965765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (219201243995890944004852815557675178287698293418386436218745716949390733566347550562777557290317460910392283853351894139055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2378413926508850295849 : Int) * (166424527495052235379608099807315513129092892653664500514962934789825560161931019360986294293071607 : Int) * (219201243995890944004852815557675178287698293418386436218745716949390733566347550562777557290317460910392283853351894139055 : Int) = (131942137968962434258892388620246499836899863461774968370814131752992899206319860807682056996914619394487583177630619781 : Int) * 1318548366350118493598761 * 498733113452629424156219285820253631330933972109426767519455000284901788025318345877283266275965765 := rfl
  have hBridge23 : ((q11EdgeS001G016082F03LogY ^ 2) * q11EdgeS001G016082F03LogH1) = N3.frac (131942137968962434258892388620246499836899863461774968370814131752992899206319860807682056996914619394487583177630619781) (219201243995890944004852815557675178287698293418386436218745716949390733566347550562777557290317460910392283853351894139055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (219201243995890944004852815557675178287698293418386436218745716949390733566347550562777557290317460910392283853351894139055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (219201243995890944004852815557675178287698293418386436218745716949390733566347550562777557290317460910392283853351894139055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 219201243995890944004852815557675178287698293418386436218745716949390733566347550562777557290317460910392283853351894139055 + (131942137968962434258892388620246499836899863461774968370814131752992899206319860807682056996914619394487583177630619781 : Int) * 1) * (219201243995890944004852815557675178287698293418386436218745716949390733566347550562777557290317460910392283853351894139055 : Int) = (219333186133859906439111707946295424787535193281848211187116531081143726465553870423585239347314375529786771436529524758836 : Int) * 1 * 219201243995890944004852815557675178287698293418386436218745716949390733566347550562777557290317460910392283853351894139055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082F03LogY ^ 2) * q11EdgeS001G016082F03LogH1)) = N3.frac (219333186133859906439111707946295424787535193281848211187116531081143726465553870423585239347314375529786771436529524758836) (219201243995890944004852815557675178287698293418386436218745716949390733566347550562777557290317460910392283853351894139055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (219201243995890944004852815557675178287698293418386436218745716949390733566347550562777557290317460910392283853351894139055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (219201243995890944004852815557675178287698293418386436218745716949390733566347550562777557290317460910392283853351894139055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (219333186133859906439111707946295424787535193281848211187116531081143726465553870423585239347314375529786771436529524758836 : Int) * 219201243995890944004852815557675178287698293418386436218745716949390733566347550562777557290317460910392283853351894139055 = (219333186133859906439111707946295424787535193281848211187116531081143726465553870423585239347314375529786771436529524758836 : Int) * 219201243995890944004852815557675178287698293418386436218745716949390733566347550562777557290317460910392283853351894139055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082F03LogY ^ 2) * q11EdgeS001G016082F03LogH1)) = q11EdgeS001G016082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082F03LogY ^ 2) 0 5 q11EdgeS001G016082F03LogH1 q11EdgeS001G016082F03LogH0 q11EdgeS001G016082F03LogH1_exact hBridge32
theorem q11EdgeS001G016082F03LogP0_exact : (q11EdgeS001G016082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G016082F03LogP0 := by
  have hBridge1 : q11EdgeS001G016082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G016082F03LogP1_exact : (q11EdgeS001G016082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G016082F03LogP1 := by
  have hBridge1 : q11EdgeS001G016082F03LogP1 = N3.frac (2378413926508850295849) (1318548366350118493598761) := rfl
  have hBridge2 : q11EdgeS001G016082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082F03LogY = N3.frac (48768985293) (1148280613069) := rfl
  have hInt4 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48768985293 : Int) * (48768985293 : Int) * (1318548366350118493598761 : Int) = (2378413926508850295849 : Int) * 1148280613069 * 1148280613069 := rfl
  have hBridge8 : (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) = N3.frac (2378413926508850295849) (1318548366350118493598761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F03LogY ^ 2) = (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) := pow_two q11EdgeS001G016082F03LogY
  have hBridge10 : (q11EdgeS001G016082F03LogY ^ 2) = N3.frac (2378413926508850295849) (1318548366350118493598761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2378413926508850295849 : Int) * (1318548366350118493598761 : Int) = (2378413926508850295849 : Int) * 1 * 1318548366350118493598761 := rfl
  have hBridge15 : (q11EdgeS001G016082F03LogP0 * (q11EdgeS001G016082F03LogY ^ 2)) = N3.frac (2378413926508850295849) (1318548366350118493598761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2378413926508850295849 : Int) * 1318548366350118493598761 = (2378413926508850295849 : Int) * 1318548366350118493598761 := rfl
  have hBridge19 : (q11EdgeS001G016082F03LogP0 * (q11EdgeS001G016082F03LogY ^ 2)) = q11EdgeS001G016082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F03LogY ^ 2) 0 q11EdgeS001G016082F03LogP0 q11EdgeS001G016082F03LogP1 q11EdgeS001G016082F03LogP0_exact hBridge19
theorem q11EdgeS001G016082F03LogP2_exact : (q11EdgeS001G016082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G016082F03LogP2 := by
  have hBridge1 : q11EdgeS001G016082F03LogP2 = N3.frac (5656852805811246736051891809933614826630801) (1738569794404566291404638511908917647332860735121) := rfl
  have hBridge2 : q11EdgeS001G016082F03LogP1 = N3.frac (2378413926508850295849) (1318548366350118493598761) := rfl
  have hBridge3 : q11EdgeS001G016082F03LogY = N3.frac (48768985293) (1148280613069) := rfl
  have hInt4 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48768985293 : Int) * (48768985293 : Int) * (1318548366350118493598761 : Int) = (2378413926508850295849 : Int) * 1148280613069 * 1148280613069 := rfl
  have hBridge8 : (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) = N3.frac (2378413926508850295849) (1318548366350118493598761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F03LogY ^ 2) = (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) := pow_two q11EdgeS001G016082F03LogY
  have hBridge10 : (q11EdgeS001G016082F03LogY ^ 2) = N3.frac (2378413926508850295849) (1318548366350118493598761) := hBridge9.trans hBridge8
  have hInt11 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1738569794404566291404638511908917647332860735121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2378413926508850295849 : Int) * (2378413926508850295849 : Int) * (1738569794404566291404638511908917647332860735121 : Int) = (5656852805811246736051891809933614826630801 : Int) * 1318548366350118493598761 * 1318548366350118493598761 := rfl
  have hBridge15 : (q11EdgeS001G016082F03LogP1 * (q11EdgeS001G016082F03LogY ^ 2)) = N3.frac (5656852805811246736051891809933614826630801) (1738569794404566291404638511908917647332860735121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1738569794404566291404638511908917647332860735121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1738569794404566291404638511908917647332860735121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5656852805811246736051891809933614826630801 : Int) * 1738569794404566291404638511908917647332860735121 = (5656852805811246736051891809933614826630801 : Int) * 1738569794404566291404638511908917647332860735121 := rfl
  have hBridge19 : (q11EdgeS001G016082F03LogP1 * (q11EdgeS001G016082F03LogY ^ 2)) = q11EdgeS001G016082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F03LogY ^ 2) 1 q11EdgeS001G016082F03LogP1 q11EdgeS001G016082F03LogP2 q11EdgeS001G016082F03LogP1_exact hBridge19
theorem q11EdgeS001G016082F03LogP3_exact : (q11EdgeS001G016082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G016082F03LogP3 := by
  have hBridge1 : q11EdgeS001G016082F03LogP3 = N3.frac (13454337493552134188259164387482995400879632740515821932745845049) (2292388362197802263903500325630838310926353340373735471680107719274785081) := rfl
  have hBridge2 : q11EdgeS001G016082F03LogP2 = N3.frac (5656852805811246736051891809933614826630801) (1738569794404566291404638511908917647332860735121) := rfl
  have hBridge3 : q11EdgeS001G016082F03LogY = N3.frac (48768985293) (1148280613069) := rfl
  have hInt4 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48768985293 : Int) * (48768985293 : Int) * (1318548366350118493598761 : Int) = (2378413926508850295849 : Int) * 1148280613069 * 1148280613069 := rfl
  have hBridge8 : (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) = N3.frac (2378413926508850295849) (1318548366350118493598761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F03LogY ^ 2) = (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) := pow_two q11EdgeS001G016082F03LogY
  have hBridge10 : (q11EdgeS001G016082F03LogY ^ 2) = N3.frac (2378413926508850295849) (1318548366350118493598761) := hBridge9.trans hBridge8
  have hInt11 : (1738569794404566291404638511908917647332860735121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2292388362197802263903500325630838310926353340373735471680107719274785081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5656852805811246736051891809933614826630801 : Int) * (2378413926508850295849 : Int) * (2292388362197802263903500325630838310926353340373735471680107719274785081 : Int) = (13454337493552134188259164387482995400879632740515821932745845049 : Int) * 1738569794404566291404638511908917647332860735121 * 1318548366350118493598761 := rfl
  have hBridge15 : (q11EdgeS001G016082F03LogP2 * (q11EdgeS001G016082F03LogY ^ 2)) = N3.frac (13454337493552134188259164387482995400879632740515821932745845049) (2292388362197802263903500325630838310926353340373735471680107719274785081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2292388362197802263903500325630838310926353340373735471680107719274785081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2292388362197802263903500325630838310926353340373735471680107719274785081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13454337493552134188259164387482995400879632740515821932745845049 : Int) * 2292388362197802263903500325630838310926353340373735471680107719274785081 = (13454337493552134188259164387482995400879632740515821932745845049 : Int) * 2292388362197802263903500325630838310926353340373735471680107719274785081 := rfl
  have hBridge19 : (q11EdgeS001G016082F03LogP2 * (q11EdgeS001G016082F03LogY ^ 2)) = q11EdgeS001G016082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F03LogY ^ 2) 2 q11EdgeS001G016082F03LogP2 q11EdgeS001G016082F03LogP3 q11EdgeS001G016082F03LogP2_exact hBridge19
theorem q11EdgeS001G016082F03LogP4_exact : (q11EdgeS001G016082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G016082F03LogP4 := by
  have hBridge1 : q11EdgeS001G016082F03LogP4 = N3.frac (31999983666614574774422598887913839610502318242002682783028895922522878608109161901601) (3022624930015935903977086580728809886854145285511677378905787880514556291062535429559292522884641) := rfl
  have hBridge2 : q11EdgeS001G016082F03LogP3 = N3.frac (13454337493552134188259164387482995400879632740515821932745845049) (2292388362197802263903500325630838310926353340373735471680107719274785081) := rfl
  have hBridge3 : q11EdgeS001G016082F03LogY = N3.frac (48768985293) (1148280613069) := rfl
  have hInt4 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48768985293 : Int) * (48768985293 : Int) * (1318548366350118493598761 : Int) = (2378413926508850295849 : Int) * 1148280613069 * 1148280613069 := rfl
  have hBridge8 : (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) = N3.frac (2378413926508850295849) (1318548366350118493598761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F03LogY ^ 2) = (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) := pow_two q11EdgeS001G016082F03LogY
  have hBridge10 : (q11EdgeS001G016082F03LogY ^ 2) = N3.frac (2378413926508850295849) (1318548366350118493598761) := hBridge9.trans hBridge8
  have hInt11 : (2292388362197802263903500325630838310926353340373735471680107719274785081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3022624930015935903977086580728809886854145285511677378905787880514556291062535429559292522884641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13454337493552134188259164387482995400879632740515821932745845049 : Int) * (2378413926508850295849 : Int) * (3022624930015935903977086580728809886854145285511677378905787880514556291062535429559292522884641 : Int) = (31999983666614574774422598887913839610502318242002682783028895922522878608109161901601 : Int) * 2292388362197802263903500325630838310926353340373735471680107719274785081 * 1318548366350118493598761 := rfl
  have hBridge15 : (q11EdgeS001G016082F03LogP3 * (q11EdgeS001G016082F03LogY ^ 2)) = N3.frac (31999983666614574774422598887913839610502318242002682783028895922522878608109161901601) (3022624930015935903977086580728809886854145285511677378905787880514556291062535429559292522884641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3022624930015935903977086580728809886854145285511677378905787880514556291062535429559292522884641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3022624930015935903977086580728809886854145285511677378905787880514556291062535429559292522884641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31999983666614574774422598887913839610502318242002682783028895922522878608109161901601 : Int) * 3022624930015935903977086580728809886854145285511677378905787880514556291062535429559292522884641 = (31999983666614574774422598887913839610502318242002682783028895922522878608109161901601 : Int) * 3022624930015935903977086580728809886854145285511677378905787880514556291062535429559292522884641 := rfl
  have hBridge19 : (q11EdgeS001G016082F03LogP3 * (q11EdgeS001G016082F03LogY ^ 2)) = q11EdgeS001G016082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F03LogY ^ 2) 3 q11EdgeS001G016082F03LogP3 q11EdgeS001G016082F03LogP4 q11EdgeS001G016082F03LogP3_exact hBridge19
theorem q11EdgeS001G016082F03LogP5_exact : (q11EdgeS001G016082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G016082F03LogP5 := by
  have hBridge1 : q11EdgeS001G016082F03LogP5 = N3.frac (76109206800731847073975011962346661100015545238288658425459777234928983901625923757163920459643108276754249) (3985477163561653527360960282866821423412696243970662476704467580898013337569955464777773768914862925643496070060943529801) := rfl
  have hBridge2 : q11EdgeS001G016082F03LogP4 = N3.frac (31999983666614574774422598887913839610502318242002682783028895922522878608109161901601) (3022624930015935903977086580728809886854145285511677378905787880514556291062535429559292522884641) := rfl
  have hBridge3 : q11EdgeS001G016082F03LogY = N3.frac (48768985293) (1148280613069) := rfl
  have hInt4 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48768985293 : Int) * (48768985293 : Int) * (1318548366350118493598761 : Int) = (2378413926508850295849 : Int) * 1148280613069 * 1148280613069 := rfl
  have hBridge8 : (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) = N3.frac (2378413926508850295849) (1318548366350118493598761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F03LogY ^ 2) = (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) := pow_two q11EdgeS001G016082F03LogY
  have hBridge10 : (q11EdgeS001G016082F03LogY ^ 2) = N3.frac (2378413926508850295849) (1318548366350118493598761) := hBridge9.trans hBridge8
  have hInt11 : (3022624930015935903977086580728809886854145285511677378905787880514556291062535429559292522884641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3985477163561653527360960282866821423412696243970662476704467580898013337569955464777773768914862925643496070060943529801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31999983666614574774422598887913839610502318242002682783028895922522878608109161901601 : Int) * (2378413926508850295849 : Int) * (3985477163561653527360960282866821423412696243970662476704467580898013337569955464777773768914862925643496070060943529801 : Int) = (76109206800731847073975011962346661100015545238288658425459777234928983901625923757163920459643108276754249 : Int) * 3022624930015935903977086580728809886854145285511677378905787880514556291062535429559292522884641 * 1318548366350118493598761 := rfl
  have hBridge15 : (q11EdgeS001G016082F03LogP4 * (q11EdgeS001G016082F03LogY ^ 2)) = N3.frac (76109206800731847073975011962346661100015545238288658425459777234928983901625923757163920459643108276754249) (3985477163561653527360960282866821423412696243970662476704467580898013337569955464777773768914862925643496070060943529801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3985477163561653527360960282866821423412696243970662476704467580898013337569955464777773768914862925643496070060943529801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3985477163561653527360960282866821423412696243970662476704467580898013337569955464777773768914862925643496070060943529801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76109206800731847073975011962346661100015545238288658425459777234928983901625923757163920459643108276754249 : Int) * 3985477163561653527360960282866821423412696243970662476704467580898013337569955464777773768914862925643496070060943529801 = (76109206800731847073975011962346661100015545238288658425459777234928983901625923757163920459643108276754249 : Int) * 3985477163561653527360960282866821423412696243970662476704467580898013337569955464777773768914862925643496070060943529801 := rfl
  have hBridge19 : (q11EdgeS001G016082F03LogP4 * (q11EdgeS001G016082F03LogY ^ 2)) = q11EdgeS001G016082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F03LogY ^ 2) 4 q11EdgeS001G016082F03LogP4 q11EdgeS001G016082F03LogP5 q11EdgeS001G016082F03LogP4_exact hBridge19
theorem q11EdgeS001G016082F03LogP6_exact : (q11EdgeS001G016082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G016082F03LogP6 := by
  have hBridge1 : q11EdgeS001G016082F03LogP6 = N3.frac (181019197390402724469829643800570296225352864160268983579972994170669383092500159741500220301932268274436267612851914173117812401) (5255044403139922259538399410684038092420965952536843348905966891984581929904482918425472609542186939634417894183382751159766172383787318740176561) := rfl
  have hBridge2 : q11EdgeS001G016082F03LogP5 = N3.frac (76109206800731847073975011962346661100015545238288658425459777234928983901625923757163920459643108276754249) (3985477163561653527360960282866821423412696243970662476704467580898013337569955464777773768914862925643496070060943529801) := rfl
  have hBridge3 : q11EdgeS001G016082F03LogY = N3.frac (48768985293) (1148280613069) := rfl
  have hInt4 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48768985293 : Int) * (48768985293 : Int) * (1318548366350118493598761 : Int) = (2378413926508850295849 : Int) * 1148280613069 * 1148280613069 := rfl
  have hBridge8 : (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) = N3.frac (2378413926508850295849) (1318548366350118493598761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F03LogY ^ 2) = (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) := pow_two q11EdgeS001G016082F03LogY
  have hBridge10 : (q11EdgeS001G016082F03LogY ^ 2) = N3.frac (2378413926508850295849) (1318548366350118493598761) := hBridge9.trans hBridge8
  have hInt11 : (3985477163561653527360960282866821423412696243970662476704467580898013337569955464777773768914862925643496070060943529801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5255044403139922259538399410684038092420965952536843348905966891984581929904482918425472609542186939634417894183382751159766172383787318740176561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76109206800731847073975011962346661100015545238288658425459777234928983901625923757163920459643108276754249 : Int) * (2378413926508850295849 : Int) * (5255044403139922259538399410684038092420965952536843348905966891984581929904482918425472609542186939634417894183382751159766172383787318740176561 : Int) = (181019197390402724469829643800570296225352864160268983579972994170669383092500159741500220301932268274436267612851914173117812401 : Int) * 3985477163561653527360960282866821423412696243970662476704467580898013337569955464777773768914862925643496070060943529801 * 1318548366350118493598761 := rfl
  have hBridge15 : (q11EdgeS001G016082F03LogP5 * (q11EdgeS001G016082F03LogY ^ 2)) = N3.frac (181019197390402724469829643800570296225352864160268983579972994170669383092500159741500220301932268274436267612851914173117812401) (5255044403139922259538399410684038092420965952536843348905966891984581929904482918425472609542186939634417894183382751159766172383787318740176561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5255044403139922259538399410684038092420965952536843348905966891984581929904482918425472609542186939634417894183382751159766172383787318740176561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5255044403139922259538399410684038092420965952536843348905966891984581929904482918425472609542186939634417894183382751159766172383787318740176561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (181019197390402724469829643800570296225352864160268983579972994170669383092500159741500220301932268274436267612851914173117812401 : Int) * 5255044403139922259538399410684038092420965952536843348905966891984581929904482918425472609542186939634417894183382751159766172383787318740176561 = (181019197390402724469829643800570296225352864160268983579972994170669383092500159741500220301932268274436267612851914173117812401 : Int) * 5255044403139922259538399410684038092420965952536843348905966891984581929904482918425472609542186939634417894183382751159766172383787318740176561 := rfl
  have hBridge19 : (q11EdgeS001G016082F03LogP5 * (q11EdgeS001G016082F03LogY ^ 2)) = q11EdgeS001G016082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F03LogY ^ 2) 5 q11EdgeS001G016082F03LogP5 q11EdgeS001G016082F03LogP6 q11EdgeS001G016082F03LogP5_exact hBridge19
def q11EdgeS001G016082F03LogPositive : QI := ⟨((3904068545625 : Rat) / 1099511627776), ((3904068545627 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G016082F03LogPositive_exact : logPos q11EdgeS001G016082F03LogArgument q11EdgeS001G016082F03LogK = q11EdgeS001G016082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G016082F03LogArgument q11EdgeS001G016082F03LogK q11EdgeS001G016082F03LogDown q11EdgeS001G016082F03LogUp q11EdgeS001G016082F03LogY q11EdgeS001G016082F03LogH0 q11EdgeS001G016082F03LogP6 q11EdgeS001G016082F03LogPositive
    q11EdgeS001G016082F03LogDown_exact q11EdgeS001G016082F03LogUp_exact q11EdgeS001G016082F03LogY_exact q11EdgeS001G016082F03LogH0_exact q11EdgeS001G016082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F03LogDown = N3.frac (598524799181) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G016082F03LogUp = N3.frac (1197049598363) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G016082F03LogY = N3.frac (48768985293) (1148280613069) := rfl
  have hBridge7 : q11EdgeS001G016082F03LogH0 = N3.frac (219333186133859906439111707946295424787535193281848211187116531081143726465553870423585239347314375529786771436529524758836) (219201243995890944004852815557675178287698293418386436218745716949390733566347550562777557290317460910392283853351894139055) := rfl
  have hBridge8 : q11EdgeS001G016082F03LogP6 = N3.frac (181019197390402724469829643800570296225352864160268983579972994170669383092500159741500220301932268274436267612851914173117812401) (5255044403139922259538399410684038092420965952536843348905966891984581929904482918425472609542186939634417894183382751159766172383787318740176561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (598524799181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598524799180 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G016082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1148280613069 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148280613068 rfl
  have hInt15 : (0 : Int) * 1148280613069 ≤ (48768985293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48768985293 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G016082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (219201243995890944004852815557675178287698293418386436218745716949390733566347550562777557290317460910392283853351894139055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (251704538841089108498757541159678034852562074027369824698015398048864335985593202147352689456800004431820694576413982692586463336309795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48768985293 : Int) * (219333186133859906439111707946295424787535193281848211187116531081143726465553870423585239347314375529786771436529524758836 : Int) * (251704538841089108498757541159678034852562074027369824698015398048864335985593202147352689456800004431820694576413982692586463336309795 : Int) = (10696656928829045306451394884816992805296491490882367815242844175373475785617811577787056218061059699259650139614060875923952255798948 : Int) * 1148280613069 * 219201243995890944004852815557675178287698293418386436218745716949390733566347550562777557290317460910392283853351894139055 := rfl
  have hBridge21 : (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogH0) = N3.frac (10696656928829045306451394884816992805296491490882367815242844175373475785617811577787056218061059699259650139614060875923952255798948) (251704538841089108498757541159678034852562074027369824698015398048864335985593202147352689456800004431820694576413982692586463336309795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (251704538841089108498757541159678034852562074027369824698015398048864335985593202147352689456800004431820694576413982692586463336309795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (251704538841089108498757541159678034852562074027369824698015398048864335985593202147352689456800004431820694576413982692586463336309795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (10696656928829045306451394884816992805296491490882367815242844175373475785617811577787056218061059699259650139614060875923952255798948 : Int) * (251704538841089108498757541159678034852562074027369824698015398048864335985593202147352689456800004431820694576413982692586463336309795 : Int) = (21393313857658090612902789769633985610592982981764735630485688350746951571235623155574112436122119398519300279228121751847904511597896 : Int) * 1 * 251704538841089108498757541159678034852562074027369824698015398048864335985593202147352689456800004431820694576413982692586463336309795 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogH0)) = N3.frac (21393313857658090612902789769633985610592982981764735630485688350746951571235623155574112436122119398519300279228121751847904511597896) (251704538841089108498757541159678034852562074027369824698015398048864335985593202147352689456800004431820694576413982692586463336309795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5255044403139922259538399410684038092420965952536843348905966891984581929904482918425472609542186939634417894183382751159766172383787318740176561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6034265608942327120771753008247255569417696066408182036491758733160272240566378830181040004271169678462414274265838714614016171191542839519077654186384075709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48768985293 : Int) * (181019197390402724469829643800570296225352864160268983579972994170669383092500159741500220301932268274436267612851914173117812401 : Int) * (6034265608942327120771753008247255569417696066408182036491758733160272240566378830181040004271169678462414274265838714614016171191542839519077654186384075709 : Int) = (8828122575283214449016253120725441401626887245967584855135761442046549876003523149033374925661194810958112823076987220095680848940702018493 : Int) * 1148280613069 * 5255044403139922259538399410684038092420965952536843348905966891984581929904482918425472609542186939634417894183382751159766172383787318740176561 := rfl
  have hBridge31 : (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogP6) = N3.frac (8828122575283214449016253120725441401626887245967584855135761442046549876003523149033374925661194810958112823076987220095680848940702018493) (6034265608942327120771753008247255569417696066408182036491758733160272240566378830181040004271169678462414274265838714614016171191542839519077654186384075709) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1148280613069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (48768985293 : Int) * (48768985293 : Int) * (1318548366350118493598761 : Int) = (2378413926508850295849 : Int) * 1148280613069 * 1148280613069 := rfl
  have hBridge36 : (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) = N3.frac (2378413926508850295849) (1318548366350118493598761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G016082F03LogY ^ 2) = (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogY) := pow_two q11EdgeS001G016082F03LogY
  have hBridge38 : (q11EdgeS001G016082F03LogY ^ 2) = N3.frac (2378413926508850295849) (1318548366350118493598761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1318548366350118493598761 - (2378413926508850295849 : Int) * 1) * (1318548366350118493598761 : Int) = (1316169952423609643302912 : Int) * 1 * 1318548366350118493598761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G016082F03LogY ^ 2)) = N3.frac (1316169952423609643302912) (1318548366350118493598761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6034265608942327120771753008247255569417696066408182036491758733160272240566378830181040004271169678462414274265838714614016171191542839519077654186384075709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1318548366350118493598761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6023380925659688317758731295628189008275192994476719264843060501496585466610502467961350353752041493297691682213557038992887088533564828148788581445117411328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1316169952423609643302912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (8828122575283214449016253120725441401626887245967584855135761442046549876003523149033374925661194810958112823076987220095680848940702018493 : Int) * 1318548366350118493598761 * (6023380925659688317758731295628189008275192994476719264843060501496585466610502467961350353752041493297691682213557038992887088533564828148788581445117411328 : Int) = (8828122575283214449016253120725441401626887245967584855135761442046549876003523149033374925661194810958112823076987220095680848940702018493 : Int) * 6034265608942327120771753008247255569417696066408182036491758733160272240566378830181040004271169678462414274265838714614016171191542839519077654186384075709 * (1316169952423609643302912 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogP6) / ((1 : Rat) - (q11EdgeS001G016082F03LogY ^ 2))) = N3.frac (8828122575283214449016253120725441401626887245967584855135761442046549876003523149033374925661194810958112823076987220095680848940702018493) (6023380925659688317758731295628189008275192994476719264843060501496585466610502467961350353752041493297691682213557038992887088533564828148788581445117411328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6023380925659688317758731295628189008275192994476719264843060501496585466610502467961350353752041493297691682213557038992887088533564828148788581445117411328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3011690462829844158879365647814094504137596497238359632421530250748292733305251233980675176876020746648845841106778519496443544266782414074394290722558705664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (8828122575283214449016253120725441401626887245967584855135761442046549876003523149033374925661194810958112823076987220095680848940702018493 : Int) * (3011690462829844158879365647814094504137596497238359632421530250748292733305251233980675176876020746648845841106778519496443544266782414074394290722558705664 : Int) = (8828122575283214449016253120725441401626887245967584855135761442046549876003523149033374925661194810958112823076987220095680848940702018493 : Int) * 1 * 6023380925659688317758731295628189008275192994476719264843060501496585466610502467961350353752041493297691682213557038992887088533564828148788581445117411328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogP6) / ((1 : Rat) - (q11EdgeS001G016082F03LogY ^ 2)))) = N3.frac (8828122575283214449016253120725441401626887245967584855135761442046549876003523149033374925661194810958112823076987220095680848940702018493) (3011690462829844158879365647814094504137596497238359632421530250748292733305251233980675176876020746648845841106778519496443544266782414074394290722558705664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G016082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G016082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G016082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G016082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1197049598363 : Int) * 549755813888 - (598524799181 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G016082F03LogUp - q11EdgeS001G016082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1197049598362 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (598524799181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1197049598362 : Int) = (1 : Int) * 1099511627776 * (598524799181 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G016082F03LogUp - q11EdgeS001G016082F03LogDown) / q11EdgeS001G016082F03LogDown) = N3.frac (1) (1197049598362) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (251704538841089108498757541159678034852562074027369824698015398048864335985593202147352689456800004431820694576413982692586463336309795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3011690462829844158879365647814094504137596497238359632421530250748292733305251233980675176876020746648845841106778519496443544266782414074394290722558705664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (165642975455641428738365110629775197727567807348109779783184163791156100331788817868937134728181141065686521260872818572304394934673032774091685989740728811520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((21393313857658090612902789769633985610592982981764735630485688350746951571235623155574112436122119398519300279228121751847904511597896 : Int) * 3011690462829844158879365647814094504137596497238359632421530250748292733305251233980675176876020746648845841106778519496443544266782414074394290722558705664 - (8828122575283214449016253120725441401626887245967584855135761442046549876003523149033374925661194810958112823076987220095680848940702018493 : Int) * 251704538841089108498757541159678034852562074027369824698015398048864335985593202147352689456800004431820694576413982692586463336309795) * (165642975455641428738365110629775197727567807348109779783184163791156100331788817868937134728181141065686521260872818572304394934673032774091685989740728811520 : Int) = (14078618441108598517806110089227997009314664281358677589798908974123491153448305926186226862633657435812495672957296674462652555452083123823962576025523919461 : Int) * 251704538841089108498757541159678034852562074027369824698015398048864335985593202147352689456800004431820694576413982692586463336309795 * 3011690462829844158879365647814094504137596497238359632421530250748292733305251233980675176876020746648845841106778519496443544266782414074394290722558705664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogP6) / ((1 : Rat) - (q11EdgeS001G016082F03LogY ^ 2))))) = N3.frac (14078618441108598517806110089227997009314664281358677589798908974123491153448305926186226862633657435812495672957296674462652555452083123823962576025523919461) (165642975455641428738365110629775197727567807348109779783184163791156100331788817868937134728181141065686521260872818572304394934673032774091685989740728811520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G016082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (165642975455641428738365110629775197727567807348109779783184163791156100331788817868937134728181141065686521260872818572304394934673032774091685989740728811520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3159389027703121733443548405261520342398983141863055797256167674849626547466064793947928137363074132264833855836349841543281458562336593133767814440550400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((14078618441108598517806110089227997009314664281358677589798908974123491153448305926186226862633657435812495672957296674462652555452083123823962576025523919461 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 165642975455641428738365110629775197727567807348109779783184163791156100331788817868937134728181141065686521260872818572304394934673032774091685989740728811520) * (3159389027703121733443548405261520342398983141863055797256167674849626547466064793947928137363074132264833855836349841543281458562336593133767814440550400000000000000000000 : Int) = (11218136320577602221392787230908404307458484230338346372745559045610565746593423367982408131539174881393252499983354772175095303785248005159233146558184706057988719518056209 : Int) * 165642975455641428738365110629775197727567807348109779783184163791156100331788817868937134728181141065686521260872818572304394934673032774091685989740728811520 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogP6) / ((1 : Rat) - (q11EdgeS001G016082F03LogY ^ 2))))) + ((q11EdgeS001G016082F03LogK : Rat) * L2.lo)) = N3.frac (11218136320577602221392787230908404307458484230338346372745559045610565746593423367982408131539174881393252499983354772175095303785248005159233146558184706057988719518056209) (3159389027703121733443548405261520342398983141863055797256167674849626547466064793947928137363074132264833855836349841543281458562336593133767814440550400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (251704538841089108498757541159678034852562074027369824698015398048864335985593202147352689456800004431820694576413982692586463336309795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3011690462829844158879365647814094504137596497238359632421530250748292733305251233980675176876020746648845841106778519496443544266782414074394290722558705664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (165642975455641428738365110629775197727567807348109779783184163791156100331788817868937134728181141065686521260872818572304394934673032774091685989740728811520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((21393313857658090612902789769633985610592982981764735630485688350746951571235623155574112436122119398519300279228121751847904511597896 : Int) * 3011690462829844158879365647814094504137596497238359632421530250748292733305251233980675176876020746648845841106778519496443544266782414074394290722558705664 + (8828122575283214449016253120725441401626887245967584855135761442046549876003523149033374925661194810958112823076987220095680848940702018493 : Int) * 251704538841089108498757541159678034852562074027369824698015398048864335985593202147352689456800004431820694576413982692586463336309795) * (165642975455641428738365110629775197727567807348109779783184163791156100331788817868937134728181141065686521260872818572304394934673032774091685989740728811520 : Int) = (14078618441108599488899593370381586401102507561157231768756506030557825218382064551306713223021203829483737495688725879855063093920677334348855959502745953691 : Int) * 251704538841089108498757541159678034852562074027369824698015398048864335985593202147352689456800004431820694576413982692586463336309795 * 3011690462829844158879365647814094504137596497238359632421530250748292733305251233980675176876020746648845841106778519496443544266782414074394290722558705664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogP6) / ((1 : Rat) - (q11EdgeS001G016082F03LogY ^ 2))))) = N3.frac (14078618441108599488899593370381586401102507561157231768756506030557825218382064551306713223021203829483737495688725879855063093920677334348855959502745953691) (165642975455641428738365110629775197727567807348109779783184163791156100331788817868937134728181141065686521260872818572304394934673032774091685989740728811520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (165642975455641428738365110629775197727567807348109779783184163791156100331788817868937134728181141065686521260872818572304394934673032774091685989740728811520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1197049598362 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (165642975455641428738365110629775197727567807348109779783184163791156100331788817868937134728181141065686521260872818572304394934673032774091685989740728811520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((14078618441108599488899593370381586401102507561157231768756506030557825218382064551306713223021203829483737495688725879855063093920677334348855959502745953691 : Int) * 1197049598362 + (1 : Int) * 165642975455641428738365110629775197727567807348109779783184163791156100331788817868937134728181141065686521260872818572304394934673032774091685989740728811520) * (165642975455641428738365110629775197727567807348109779783184163791156100331788817868937134728181141065686521260872818572304394934673032774091685989740728811520 : Int) = (14078618441246975522509480021520653190979524018575638461845464034522654557354774251530569700510201816580646298741183472807601030384263751204120422715477386651 : Int) * 165642975455641428738365110629775197727567807348109779783184163791156100331788817868937134728181141065686521260872818572304394934673032774091685989740728811520 * 1197049598362 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogP6) / ((1 : Rat) - (q11EdgeS001G016082F03LogY ^ 2))))) + ((q11EdgeS001G016082F03LogUp - q11EdgeS001G016082F03LogDown) / q11EdgeS001G016082F03LogDown)) = N3.frac (14078618441246975522509480021520653190979524018575638461845464034522654557354774251530569700510201816580646298741183472807601030384263751204120422715477386651) (165642975455641428738365110629775197727567807348109779783184163791156100331788817868937134728181141065686521260872818572304394934673032774091685989740728811520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G016082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (165642975455641428738365110629775197727567807348109779783184163791156100331788817868937134728181141065686521260872818572304394934673032774091685989740728811520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3159389027703121733443548405261520342398983141863055797256167674849626547466064793947928137363074132264833855836349841543281458562336593133767814440550400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((14078618441246975522509480021520653190979524018575638461845464034522654557354774251530569700510201816580646298741183472807601030384263751204120422715477386651 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 165642975455641428738365110629775197727567807348109779783184163791156100331788817868937134728181141065686521260872818572304394934673032774091685989740728811520) * (3159389027703121733443548405261520342398983141863055797256167674849626547466064793947928137363074132264833855836349841543281458562336593133767814440550400000000000000000000 : Int) = (11218136320580241553315920791271618100743027940863207457887397006752909502369302067176364951827556238016193255816499770795574526678706270849877979576741656265898464351977711 : Int) * 165642975455641428738365110629775197727567807348109779783184163791156100331788817868937134728181141065686521260872818572304394934673032774091685989740728811520 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogP6) / ((1 : Rat) - (q11EdgeS001G016082F03LogY ^ 2))))) + ((q11EdgeS001G016082F03LogUp - q11EdgeS001G016082F03LogDown) / q11EdgeS001G016082F03LogDown)) + ((q11EdgeS001G016082F03LogK : Rat) * L2.hi)) = N3.frac (11218136320580241553315920791271618100743027940863207457887397006752909502369302067176364951827556238016193255816499770795574526678706270849877979576741656265898464351977711) (3159389027703121733443548405261520342398983141863055797256167674849626547466064793947928137363074132264833855836349841543281458562336593133767814440550400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3159389027703121733443548405261520342398983141863055797256167674849626547466064793947928137363074132264833855836349841543281458562336593133767814440550400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3904068545625 : Int) * 3159389027703121733443548405261520342398983141863055797256167674849626547466064793947928137363074132264833855836349841543281458562336593133767814440550400000000000000000000 ≤ (11218136320577602221392787230908404307458484230338346372745559045610565746593423367982408131539174881393252499983354772175095303785248005159233146558184706057988719518056209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2837482813334072553095378326457835508748444217463468603074766080974045036350700423944848022397992152400574576958620133361121931019010648729564900975265245943884581053661184 rfl
  have hInt114 : (11218136320577602221392787230908404307458484230338346372745559045610565746593423367982408131539174881393252499983354772175095303785248005159233146558184706057988719518056209 : Int) * 1099511627776 < ((3904068545625 : Int)+1) * 3159389027703121733443548405261520342398983141863055797256167674849626547466064793947928137363074132264833855836349841543281458562336593133767814440550400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321906214369049180348170078803684833650538924399587194181401593875581511115364370003080114965081979864259278877729708182159527543325944404202913465285154056115418946338815 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogP6) / ((1 : Rat) - (q11EdgeS001G016082F03LogY ^ 2))))) + ((q11EdgeS001G016082F03LogK : Rat) * L2.lo))) = N3.frac (3904068545625) 1099511627776 := root129_rdn_cert (3904068545625 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3159389027703121733443548405261520342398983141863055797256167674849626547466064793947928137363074132264833855836349841543281458562336593133767814440550400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3904068545627 : Int)-1) * 3159389027703121733443548405261520342398983141863055797256167674849626547466064793947928137363074132264833855836349841543281458562336593133767814440550400000000000000000000 < (11218136320580241553315920791271618100743027940863207457887397006752909502369302067176364951827556238016193255816499770795574526678706270849877979576741656265898464351977711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2580069924676692285263381566180547866962416116180397301866017759010208876357558247532207045775666730248765207758655104591662803899467262913061024191740018781722026480500735 rfl
  have hInt118 : (11218136320580241553315920791271618100743027940863207457887397006752909502369302067176364951827556238016193255816499770795574526678706270849877979576741656265898464351977711 : Int) * 1099511627776 ≤ (3904068545627 : Int) * 3159389027703121733443548405261520342398983141863055797256167674849626547466064793947928137363074132264833855836349841543281458562336593133767814440550400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 579319103026429448180166839080972475436567025682658495390149915839417671108506546415721091587407402016068648077694736951618654662869330220706790248810381218277973519499264 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogP6) / ((1 : Rat) - (q11EdgeS001G016082F03LogY ^ 2))))) + ((q11EdgeS001G016082F03LogUp - q11EdgeS001G016082F03LogDown) / q11EdgeS001G016082F03LogDown)) + ((q11EdgeS001G016082F03LogK : Rat) * L2.hi))) = N3.frac (3904068545627) 1099511627776 := root129_rup_cert (3904068545627 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G016082F03LogPositive.lo = N3.frac (3904068545625) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G016082F03LogPositive.hi = N3.frac (3904068545627) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3904068545625 : Int) * 1099511627776 = (3904068545625 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogP6) / ((1 : Rat) - (q11EdgeS001G016082F03LogY ^ 2))))) + ((q11EdgeS001G016082F03LogK : Rat) * L2.lo))) = q11EdgeS001G016082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3904068545627 : Int) * 1099511627776 = (3904068545627 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082F03LogY * q11EdgeS001G016082F03LogP6) / ((1 : Rat) - (q11EdgeS001G016082F03LogY ^ 2))))) + ((q11EdgeS001G016082F03LogUp - q11EdgeS001G016082F03LogDown) / q11EdgeS001G016082F03LogDown)) + ((q11EdgeS001G016082F03LogK : Rat) * L2.hi))) = q11EdgeS001G016082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G016082F03LogValue : QI := ⟨((3904068545625 : Rat) / 1099511627776), ((3904068545627 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G016082F03LogValue_exact : logI q11EdgeS001G016082F03LogArgument = q11EdgeS001G016082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G016082F03LogArgument q11EdgeS001G016082F03LogK q11EdgeS001G016082F03LogPositive q11EdgeS001G016082F03LogValue q11EdgeS001G016082F03LogK_exact q11EdgeS001G016082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F03LogArgument = N3.frac (213439113188158362907248684335981322079561) (6126489743345005395941623882764025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6126489743345005395941623882764025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6126489743345005395941623882764024999999 rfl
  have hInt7 : (0 : Int) * 6126489743345005395941623882764025000000 < (213439113188158362907248684335981322079561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213439113188158362907248684335981322079560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G016082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082F03LogPositive.lo = N3.frac (3904068545625) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G016082F03LogPositive.hi = N3.frac (3904068545627) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G016082F03LogValue.lo = N3.frac (3904068545625) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G016082F03LogValue.hi = N3.frac (3904068545627) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3904068545625 : Int) * 1099511627776 = (3904068545625 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G016082F03LogPositive.lo = q11EdgeS001G016082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3904068545627 : Int) * 1099511627776 = (3904068545627 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G016082F03LogPositive.hi = q11EdgeS001G016082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G016082F03AtanMagnitude : Rat := ((461929573074817591581 : Rat) / 7757751418750000000)
def q11EdgeS001G016082F03AtanReduced : Rat := ((7757751418750000000 : Rat) / 461929573074817591581)
def q11EdgeS001G016082F03AtanRatio : Rat := ((7757751418750000000 : Rat) / 461929573074817591581)
def q11EdgeS001G016082F03AtanDown : Rat := ((18465450985 : Rat) / 1099511627776)
def q11EdgeS001G016082F03AtanUp : Rat := ((9232725493 : Rat) / 549755813888)
def q11EdgeS001G016082F03AtanIndex : Nat := 0
theorem q11EdgeS001G016082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G016082F03AtanArgument = q11EdgeS001G016082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G016082F03AtanArgument = N3.frac (461929573074817591581) (7757751418750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt5 : (0 : Int) * 7757751418750000000 ≤ (461929573074817591581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 461929573074817591581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G016082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G016082F03AtanMagnitude = N3.frac (461929573074817591581) (7757751418750000000) := rfl
  have hInt8 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (461929573074817591581 : Int) * 7757751418750000000 = (461929573074817591581 : Int) * 7757751418750000000 := rfl
  have hBridge11 : q11EdgeS001G016082F03AtanArgument = q11EdgeS001G016082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G016082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G016082F03AtanMagnitude = q11EdgeS001G016082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G016082F03AtanMagnitude = N3.frac (461929573074817591581) (7757751418750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt5 : (1 : Int) * 7757751418750000000 < (461929573074817591581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454171821656067591580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G016082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7757751418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (461929573074817591581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (461929573074817591581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7757751418750000000 * (461929573074817591581 : Int) = (7757751418750000000 : Int) * 1 * (461929573074817591581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G016082F03AtanMagnitude) = N3.frac (7757751418750000000) (461929573074817591581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G016082F03AtanReduced = N3.frac (7757751418750000000) (461929573074817591581) := rfl
  have hInt14 : (461929573074817591581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (461929573074817591581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7757751418750000000 : Int) * 461929573074817591581 = (7757751418750000000 : Int) * 461929573074817591581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G016082F03AtanMagnitude) = q11EdgeS001G016082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G016082F03AtanIndex_exact : atIdx q11EdgeS001G016082F03AtanReduced = q11EdgeS001G016082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G016082F03AtanReduced = N3.frac (7757751418750000000) (461929573074817591581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (461929573074817591581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461929573074817591580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7757751418750000000 : Int) * 8 < (1 : Int) * 461929573074817591581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399867561724817591580 rfl
  have hBridge13 : q11EdgeS001G016082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G016082F03AtanIndex]
theorem q11EdgeS001G016082F03AtanRatio_exact : (q11EdgeS001G016082F03AtanReduced - (q11EdgeS001G016082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G016082F03AtanReduced * ((q11EdgeS001G016082F03AtanIndex : Rat) / 4)) = q11EdgeS001G016082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G016082F03AtanReduced = N3.frac (7757751418750000000) (461929573074817591581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G016082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G016082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G016082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G016082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (461929573074817591581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (461929573074817591581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7757751418750000000 : Int) * 1 - (0 : Int) * 461929573074817591581) * (461929573074817591581 : Int) = (7757751418750000000 : Int) * 461929573074817591581 * 1 := rfl
  have hBridge16 : (q11EdgeS001G016082F03AtanReduced - ((q11EdgeS001G016082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (7757751418750000000) (461929573074817591581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (461929573074817591581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7757751418750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 461929573074817591581 * 1 := rfl
  have hBridge22 : (q11EdgeS001G016082F03AtanReduced * ((q11EdgeS001G016082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G016082F03AtanReduced * ((q11EdgeS001G016082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (461929573074817591581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (461929573074817591581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7757751418750000000 : Int) * 1 * (461929573074817591581 : Int) = (7757751418750000000 : Int) * 461929573074817591581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082F03AtanReduced - ((q11EdgeS001G016082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082F03AtanReduced * ((q11EdgeS001G016082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7757751418750000000) (461929573074817591581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G016082F03AtanRatio = N3.frac (7757751418750000000) (461929573074817591581) := rfl
  have hInt35 : (461929573074817591581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (461929573074817591581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7757751418750000000 : Int) * 461929573074817591581 = (7757751418750000000 : Int) * 461929573074817591581 := rfl
  have hBridge38 : ((q11EdgeS001G016082F03AtanReduced - ((q11EdgeS001G016082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082F03AtanReduced * ((q11EdgeS001G016082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G016082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G016082F03AtanDown_exact : rdn q11EdgeS001G016082F03AtanRatio = q11EdgeS001G016082F03AtanDown := by
  have hBridge1 : q11EdgeS001G016082F03AtanRatio = N3.frac (7757751418750000000) (461929573074817591581) := rfl
  have hInt2 : 0 < (461929573074817591581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18465450985 : Int) * 461929573074817591581 ≤ (7757751418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176365932045295842715 rfl
  have hInt4 : (7757751418750000000 : Int) * 1099511627776 < ((18465450985 : Int)+1) * 461929573074817591581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285563641029521748865 rfl
  have hBridge5 : (rdn q11EdgeS001G016082F03AtanRatio) = N3.frac (18465450985) 1099511627776 := root129_rdn_cert (18465450985 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082F03AtanDown = N3.frac (18465450985) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18465450985 : Int) * 1099511627776 = (18465450985 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G016082F03AtanRatio) = q11EdgeS001G016082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G016082F03AtanUp_exact : rup q11EdgeS001G016082F03AtanRatio = q11EdgeS001G016082F03AtanUp := by
  have hBridge1 : q11EdgeS001G016082F03AtanRatio = N3.frac (7757751418750000000) (461929573074817591581) := rfl
  have hInt2 : 0 < (461929573074817591581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18465450986 : Int)-1) * 461929573074817591581 < (7757751418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176365932045295842714 rfl
  have hInt4 : (7757751418750000000 : Int) * 1099511627776 ≤ (18465450986 : Int) * 461929573074817591581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 285563641029521748866 rfl
  have hBridge5 : (rup q11EdgeS001G016082F03AtanRatio) = N3.frac (18465450986) 1099511627776 := root129_rup_cert (18465450986 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082F03AtanUp = N3.frac (9232725493) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18465450986 : Int) * 549755813888 = (9232725493 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G016082F03AtanRatio) = q11EdgeS001G016082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G016082F03AtanH0 : Rat := ((1789330953525951986700778544989697013687533141375095941136773231442982409966765924459843221162402566396468001738738713368593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G016082F03AtanH1 : Rat := ((493329522971085212059422946837610667695561594900875140903026829742193037478528540627940089282191871 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G016082F03AtanH2 : Rat := ((1224178395442591311946209078973621649332219835867888288810531091864499955893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G016082F03AtanH3 : Rat := ((144656929179571438346286274827144282118253781504799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G016082F03AtanH4 : Rat := ((13295115259840205984535911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G016082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082F03AtanP1 : Rat := ((340972880079437470225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G016082F03AtanP2 : Rat := ((116262504949666446011375307675747761550625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G016082F03AtanP3 : Rat := ((39642361157937622411086194847796016424262298812788173267640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G016082F03AtanP4 : Rat := ((13516970057171214857992970188182121685838362363192911598537348074430343104437890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G016082F03AtanP5 : Rat := ((4608920210341187689677408992827494168313791567757604777727580911540836188921349811726569001885244140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G016082F03AtanP6 : Rat := ((1571516798176361511148231249412175746476039561134813599084133918389156604766540272420908205627375805060698300287754150390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G016082F03AtanH6_exact : hsum (-q11EdgeS001G016082F03AtanDown ^ 2) 6 0 = q11EdgeS001G016082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G016082F03AtanDown = N3.frac (18465450985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18465450985 : Int) * (18465450985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (340972880079437470225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F03AtanDown ^ 2) = (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) := pow_two q11EdgeS001G016082F03AtanDown
  have hBridge8 : (q11EdgeS001G016082F03AtanDown ^ 2) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F03AtanDown ^ 2)) = N3.frac (-340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G016082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G016082F03AtanH5_exact : hsum (-q11EdgeS001G016082F03AtanDown ^ 2) 5 1 = q11EdgeS001G016082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G016082F03AtanDown = N3.frac (18465450985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18465450985 : Int) * (18465450985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (340972880079437470225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F03AtanDown ^ 2) = (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) := pow_two q11EdgeS001G016082F03AtanDown
  have hBridge8 : (q11EdgeS001G016082F03AtanDown ^ 2) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F03AtanDown ^ 2)) = N3.frac (-340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-340972880079437470225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082F03AtanDown ^ 2)) * q11EdgeS001G016082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082F03AtanDown ^ 2)) * q11EdgeS001G016082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082F03AtanDown ^ 2)) * q11EdgeS001G016082F03AtanH6)) = q11EdgeS001G016082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082F03AtanDown ^ 2) 5 0 q11EdgeS001G016082F03AtanH6 q11EdgeS001G016082F03AtanH5 q11EdgeS001G016082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0646bceedfa34623 : q11EdgeS001G016082F03AtanH4 = N3.frac (13295115259840205984535911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G016082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F03AtanH4_exact : hsum (-q11EdgeS001G016082F03AtanDown ^ 2) 4 2 = q11EdgeS001G016082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G016082F03AtanDown = N3.frac (18465450985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18465450985 : Int) * (18465450985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (340972880079437470225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F03AtanDown ^ 2) = (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) := pow_two q11EdgeS001G016082F03AtanDown
  have hBridge8 : (q11EdgeS001G016082F03AtanDown ^ 2) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F03AtanDown ^ 2)) = N3.frac (-340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F03AtanH4 = N3.frac (13295115259840205984535911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0646bceedfa34623
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-340972880079437470225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-340972880079437470225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082F03AtanDown ^ 2)) * q11EdgeS001G016082F03AtanH5) = N3.frac (-340972880079437470225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-340972880079437470225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295115259840205984535911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082F03AtanDown ^ 2)) * q11EdgeS001G016082F03AtanH5)) = N3.frac (13295115259840205984535911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295115259840205984535911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295115259840205984535911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082F03AtanDown ^ 2)) * q11EdgeS001G016082F03AtanH5)) = q11EdgeS001G016082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082F03AtanDown ^ 2) 4 1 q11EdgeS001G016082F03AtanH5 q11EdgeS001G016082F03AtanH4 q11EdgeS001G016082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_386a8fd28c275a00 : q11EdgeS001G016082F03AtanH3 = N3.frac (144656929179571438346286274827144282118253781504799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G016082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F03AtanH3_exact : hsum (-q11EdgeS001G016082F03AtanDown ^ 2) 3 3 = q11EdgeS001G016082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G016082F03AtanDown = N3.frac (18465450985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18465450985 : Int) * (18465450985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (340972880079437470225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F03AtanDown ^ 2) = (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) := pow_two q11EdgeS001G016082F03AtanDown
  have hBridge8 : (q11EdgeS001G016082F03AtanDown ^ 2) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F03AtanDown ^ 2)) = N3.frac (-340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F03AtanH3 = N3.frac (144656929179571438346286274827144282118253781504799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_386a8fd28c275a00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082F03AtanH4 = N3.frac (13295115259840205984535911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0646bceedfa34623
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-340972880079437470225 : Int) * (13295115259840205984535911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-4533273741135793696931944538248118240505749975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082F03AtanDown ^ 2)) * q11EdgeS001G016082F03AtanH4) = N3.frac (-4533273741135793696931944538248118240505749975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-4533273741135793696931944538248118240505749975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144656929179571438346286274827144282118253781504799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082F03AtanDown ^ 2)) * q11EdgeS001G016082F03AtanH4)) = N3.frac (144656929179571438346286274827144282118253781504799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144656929179571438346286274827144282118253781504799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144656929179571438346286274827144282118253781504799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082F03AtanDown ^ 2)) * q11EdgeS001G016082F03AtanH4)) = q11EdgeS001G016082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082F03AtanDown ^ 2) 3 2 q11EdgeS001G016082F03AtanH4 q11EdgeS001G016082F03AtanH3 q11EdgeS001G016082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8a038177c36d25e7 : q11EdgeS001G016082F03AtanH2 = N3.frac (1224178395442591311946209078973621649332219835867888288810531091864499955893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G016082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F03AtanH2_exact : hsum (-q11EdgeS001G016082F03AtanDown ^ 2) 2 4 = q11EdgeS001G016082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G016082F03AtanDown = N3.frac (18465450985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18465450985 : Int) * (18465450985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (340972880079437470225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F03AtanDown ^ 2) = (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) := pow_two q11EdgeS001G016082F03AtanDown
  have hBridge8 : (q11EdgeS001G016082F03AtanDown ^ 2) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F03AtanDown ^ 2)) = N3.frac (-340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F03AtanH2 = N3.frac (1224178395442591311946209078973621649332219835867888288810531091864499955893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a038177c36d25e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082F03AtanH3 = N3.frac (144656929179571438346286274827144282118253781504799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_386a8fd28c275a00
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-340972880079437470225 : Int) * (144656929179571438346286274827144282118253781504799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-49324089765805691003217808244176427245300933383129833548401126257109775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082F03AtanDown ^ 2)) * q11EdgeS001G016082F03AtanH3) = N3.frac (-49324089765805691003217808244176427245300933383129833548401126257109775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-49324089765805691003217808244176427245300933383129833548401126257109775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224178395442591311946209078973621649332219835867888288810531091864499955893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082F03AtanDown ^ 2)) * q11EdgeS001G016082F03AtanH3)) = N3.frac (1224178395442591311946209078973621649332219835867888288810531091864499955893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224178395442591311946209078973621649332219835867888288810531091864499955893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224178395442591311946209078973621649332219835867888288810531091864499955893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082F03AtanDown ^ 2)) * q11EdgeS001G016082F03AtanH3)) = q11EdgeS001G016082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082F03AtanDown ^ 2) 2 3 q11EdgeS001G016082F03AtanH3 q11EdgeS001G016082F03AtanH2 q11EdgeS001G016082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3a4d30f9bc766f83 : q11EdgeS001G016082F03AtanH1 = N3.frac (493329522971085212059422946837610667695561594900875140903026829742193037478528540627940089282191871) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G016082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F03AtanH1_exact : hsum (-q11EdgeS001G016082F03AtanDown ^ 2) 1 5 = q11EdgeS001G016082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G016082F03AtanDown = N3.frac (18465450985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18465450985 : Int) * (18465450985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (340972880079437470225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F03AtanDown ^ 2) = (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) := pow_two q11EdgeS001G016082F03AtanDown
  have hBridge8 : (q11EdgeS001G016082F03AtanDown ^ 2) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F03AtanDown ^ 2)) = N3.frac (-340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F03AtanH1 = N3.frac (493329522971085212059422946837610667695561594900875140903026829742193037478528540627940089282191871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3a4d30f9bc766f83
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082F03AtanH2 = N3.frac (1224178395442591311946209078973621649332219835867888288810531091864499955893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a038177c36d25e7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-340972880079437470225 : Int) * (1224178395442591311946209078973621649332219835867888288810531091864499955893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-83482326645016973827067287555870777663149763511648954739781664739719176799426427364152800157185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082F03AtanDown ^ 2)) * q11EdgeS001G016082F03AtanH2) = N3.frac (-83482326645016973827067287555870777663149763511648954739781664739719176799426427364152800157185) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-83482326645016973827067287555870777663149763511648954739781664739719176799426427364152800157185 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493329522971085212059422946837610667695561594900875140903026829742193037478528540627940089282191871 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082F03AtanDown ^ 2)) * q11EdgeS001G016082F03AtanH2)) = N3.frac (493329522971085212059422946837610667695561594900875140903026829742193037478528540627940089282191871) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493329522971085212059422946837610667695561594900875140903026829742193037478528540627940089282191871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493329522971085212059422946837610667695561594900875140903026829742193037478528540627940089282191871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082F03AtanDown ^ 2)) * q11EdgeS001G016082F03AtanH2)) = q11EdgeS001G016082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082F03AtanDown ^ 2) 1 4 q11EdgeS001G016082F03AtanH2 q11EdgeS001G016082F03AtanH1 q11EdgeS001G016082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_447b655b6dba7681 : q11EdgeS001G016082F03AtanH0 = N3.frac (1789330953525951986700778544989697013687533141375095941136773231442982409966765924459843221162402566396468001738738713368593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G016082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F03AtanH0_exact : hsum (-q11EdgeS001G016082F03AtanDown ^ 2) 0 6 = q11EdgeS001G016082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G016082F03AtanDown = N3.frac (18465450985) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18465450985 : Int) * (18465450985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (340972880079437470225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082F03AtanDown ^ 2) = (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) := pow_two q11EdgeS001G016082F03AtanDown
  have hBridge8 : (q11EdgeS001G016082F03AtanDown ^ 2) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082F03AtanDown ^ 2)) = N3.frac (-340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082F03AtanH0 = N3.frac (1789330953525951986700778544989697013687533141375095941136773231442982409966765924459843221162402566396468001738738713368593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_447b655b6dba7681
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082F03AtanH1 = N3.frac (493329522971085212059422946837610667695561594900875140903026829742193037478528540627940089282191871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3a4d30f9bc766f83
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-340972880079437470225 : Int) * (493329522971085212059422946837610667695561594900875140903026829742193037478528540627940089282191871 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-168211988275665930773441208390215222952973055555953254873702639686392090905023418501008660732950788612896438375299540975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082F03AtanDown ^ 2)) * q11EdgeS001G016082F03AtanH1) = N3.frac (-168211988275665930773441208390215222952973055555953254873702639686392090905023418501008660732950788612896438375299540975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-168211988275665930773441208390215222952973055555953254873702639686392090905023418501008660732950788612896438375299540975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789330953525951986700778544989697013687533141375095941136773231442982409966765924459843221162402566396468001738738713368593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082F03AtanDown ^ 2)) * q11EdgeS001G016082F03AtanH1)) = N3.frac (1789330953525951986700778544989697013687533141375095941136773231442982409966765924459843221162402566396468001738738713368593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789330953525951986700778544989697013687533141375095941136773231442982409966765924459843221162402566396468001738738713368593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789330953525951986700778544989697013687533141375095941136773231442982409966765924459843221162402566396468001738738713368593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082F03AtanDown ^ 2)) * q11EdgeS001G016082F03AtanH1)) = q11EdgeS001G016082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082F03AtanDown ^ 2) 0 5 q11EdgeS001G016082F03AtanH1 q11EdgeS001G016082F03AtanH0 q11EdgeS001G016082F03AtanH1_exact hBridge33
theorem q11EdgeS001G016082F03AtanP0_exact : (q11EdgeS001G016082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G016082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G016082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_547d3e39f66e98f2 : q11EdgeS001G016082F03AtanP1 = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G016082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F03AtanP1_exact : (q11EdgeS001G016082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G016082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G016082F03AtanP1 = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_547d3e39f66e98f2
  have hBridge2 : q11EdgeS001G016082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082F03AtanDown = N3.frac (18465450985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18465450985 : Int) * (18465450985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (340972880079437470225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F03AtanDown ^ 2) = (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) := pow_two q11EdgeS001G016082F03AtanDown
  have hBridge10 : (q11EdgeS001G016082F03AtanDown ^ 2) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (340972880079437470225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (340972880079437470225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F03AtanP0 * (q11EdgeS001G016082F03AtanDown ^ 2)) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (340972880079437470225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (340972880079437470225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082F03AtanP0 * (q11EdgeS001G016082F03AtanDown ^ 2)) = q11EdgeS001G016082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F03AtanDown ^ 2) 0 q11EdgeS001G016082F03AtanP0 q11EdgeS001G016082F03AtanP1 q11EdgeS001G016082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_12becb2372e4f171 : q11EdgeS001G016082F03AtanP2 = N3.frac (116262504949666446011375307675747761550625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G016082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F03AtanP2_exact : (q11EdgeS001G016082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G016082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G016082F03AtanP2 = N3.frac (116262504949666446011375307675747761550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_12becb2372e4f171
  have hBridge2 : q11EdgeS001G016082F03AtanP1 = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_547d3e39f66e98f2
  have hBridge3 : q11EdgeS001G016082F03AtanDown = N3.frac (18465450985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18465450985 : Int) * (18465450985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (340972880079437470225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F03AtanDown ^ 2) = (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) := pow_two q11EdgeS001G016082F03AtanDown
  have hBridge10 : (q11EdgeS001G016082F03AtanDown ^ 2) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (340972880079437470225 : Int) * (340972880079437470225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (116262504949666446011375307675747761550625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F03AtanP1 * (q11EdgeS001G016082F03AtanDown ^ 2)) = N3.frac (116262504949666446011375307675747761550625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116262504949666446011375307675747761550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (116262504949666446011375307675747761550625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082F03AtanP1 * (q11EdgeS001G016082F03AtanDown ^ 2)) = q11EdgeS001G016082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F03AtanDown ^ 2) 1 q11EdgeS001G016082F03AtanP1 q11EdgeS001G016082F03AtanP2 q11EdgeS001G016082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5817c5e0d7ec0aa1 : q11EdgeS001G016082F03AtanP3 = N3.frac (39642361157937622411086194847796016424262298812788173267640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G016082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F03AtanP3_exact : (q11EdgeS001G016082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G016082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G016082F03AtanP3 = N3.frac (39642361157937622411086194847796016424262298812788173267640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5817c5e0d7ec0aa1
  have hBridge2 : q11EdgeS001G016082F03AtanP2 = N3.frac (116262504949666446011375307675747761550625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_12becb2372e4f171
  have hBridge3 : q11EdgeS001G016082F03AtanDown = N3.frac (18465450985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18465450985 : Int) * (18465450985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (340972880079437470225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F03AtanDown ^ 2) = (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) := pow_two q11EdgeS001G016082F03AtanDown
  have hBridge10 : (q11EdgeS001G016082F03AtanDown ^ 2) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (116262504949666446011375307675747761550625 : Int) * (340972880079437470225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (39642361157937622411086194847796016424262298812788173267640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F03AtanP2 * (q11EdgeS001G016082F03AtanDown ^ 2)) = N3.frac (39642361157937622411086194847796016424262298812788173267640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39642361157937622411086194847796016424262298812788173267640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (39642361157937622411086194847796016424262298812788173267640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082F03AtanP2 * (q11EdgeS001G016082F03AtanDown ^ 2)) = q11EdgeS001G016082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F03AtanDown ^ 2) 2 q11EdgeS001G016082F03AtanP2 q11EdgeS001G016082F03AtanP3 q11EdgeS001G016082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f7ad5036efe7c5cb : q11EdgeS001G016082F03AtanP4 = N3.frac (13516970057171214857992970188182121685838362363192911598537348074430343104437890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G016082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F03AtanP4_exact : (q11EdgeS001G016082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G016082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G016082F03AtanP4 = N3.frac (13516970057171214857992970188182121685838362363192911598537348074430343104437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f7ad5036efe7c5cb
  have hBridge2 : q11EdgeS001G016082F03AtanP3 = N3.frac (39642361157937622411086194847796016424262298812788173267640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5817c5e0d7ec0aa1
  have hBridge3 : q11EdgeS001G016082F03AtanDown = N3.frac (18465450985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18465450985 : Int) * (18465450985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (340972880079437470225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F03AtanDown ^ 2) = (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) := pow_two q11EdgeS001G016082F03AtanDown
  have hBridge10 : (q11EdgeS001G016082F03AtanDown ^ 2) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39642361157937622411086194847796016424262298812788173267640625 : Int) * (340972880079437470225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (13516970057171214857992970188182121685838362363192911598537348074430343104437890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F03AtanP3 * (q11EdgeS001G016082F03AtanDown ^ 2)) = N3.frac (13516970057171214857992970188182121685838362363192911598537348074430343104437890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13516970057171214857992970188182121685838362363192911598537348074430343104437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (13516970057171214857992970188182121685838362363192911598537348074430343104437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082F03AtanP3 * (q11EdgeS001G016082F03AtanDown ^ 2)) = q11EdgeS001G016082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F03AtanDown ^ 2) 3 q11EdgeS001G016082F03AtanP3 q11EdgeS001G016082F03AtanP4 q11EdgeS001G016082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d1d0ed7fbaab6ff1 : q11EdgeS001G016082F03AtanP5 = N3.frac (4608920210341187689677408992827494168313791567757604777727580911540836188921349811726569001885244140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G016082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F03AtanP5_exact : (q11EdgeS001G016082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G016082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G016082F03AtanP5 = N3.frac (4608920210341187689677408992827494168313791567757604777727580911540836188921349811726569001885244140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d1d0ed7fbaab6ff1
  have hBridge2 : q11EdgeS001G016082F03AtanP4 = N3.frac (13516970057171214857992970188182121685838362363192911598537348074430343104437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f7ad5036efe7c5cb
  have hBridge3 : q11EdgeS001G016082F03AtanDown = N3.frac (18465450985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18465450985 : Int) * (18465450985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (340972880079437470225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F03AtanDown ^ 2) = (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) := pow_two q11EdgeS001G016082F03AtanDown
  have hBridge10 : (q11EdgeS001G016082F03AtanDown ^ 2) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13516970057171214857992970188182121685838362363192911598537348074430343104437890625 : Int) * (340972880079437470225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4608920210341187689677408992827494168313791567757604777727580911540836188921349811726569001885244140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F03AtanP4 * (q11EdgeS001G016082F03AtanDown ^ 2)) = N3.frac (4608920210341187689677408992827494168313791567757604777727580911540836188921349811726569001885244140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4608920210341187689677408992827494168313791567757604777727580911540836188921349811726569001885244140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4608920210341187689677408992827494168313791567757604777727580911540836188921349811726569001885244140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082F03AtanP4 * (q11EdgeS001G016082F03AtanDown ^ 2)) = q11EdgeS001G016082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F03AtanDown ^ 2) 4 q11EdgeS001G016082F03AtanP4 q11EdgeS001G016082F03AtanP5 q11EdgeS001G016082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ad03745fb2a172dd : q11EdgeS001G016082F03AtanP6 = N3.frac (1571516798176361511148231249412175746476039561134813599084133918389156604766540272420908205627375805060698300287754150390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G016082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F03AtanP6_exact : (q11EdgeS001G016082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G016082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G016082F03AtanP6 = N3.frac (1571516798176361511148231249412175746476039561134813599084133918389156604766540272420908205627375805060698300287754150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ad03745fb2a172dd
  have hBridge2 : q11EdgeS001G016082F03AtanP5 = N3.frac (4608920210341187689677408992827494168313791567757604777727580911540836188921349811726569001885244140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d1d0ed7fbaab6ff1
  have hBridge3 : q11EdgeS001G016082F03AtanDown = N3.frac (18465450985) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18465450985 : Int) * (18465450985 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (340972880079437470225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082F03AtanDown ^ 2) = (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanDown) := pow_two q11EdgeS001G016082F03AtanDown
  have hBridge10 : (q11EdgeS001G016082F03AtanDown ^ 2) = N3.frac (340972880079437470225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4608920210341187689677408992827494168313791567757604777727580911540836188921349811726569001885244140625 : Int) * (340972880079437470225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1571516798176361511148231249412175746476039561134813599084133918389156604766540272420908205627375805060698300287754150390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082F03AtanP5 * (q11EdgeS001G016082F03AtanDown ^ 2)) = N3.frac (1571516798176361511148231249412175746476039561134813599084133918389156604766540272420908205627375805060698300287754150390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1571516798176361511148231249412175746476039561134813599084133918389156604766540272420908205627375805060698300287754150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1571516798176361511148231249412175746476039561134813599084133918389156604766540272420908205627375805060698300287754150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082F03AtanP5 * (q11EdgeS001G016082F03AtanDown ^ 2)) = q11EdgeS001G016082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082F03AtanDown ^ 2) 5 q11EdgeS001G016082F03AtanP5 q11EdgeS001G016082F03AtanP6 q11EdgeS001G016082F03AtanP5_exact hBridge19
def q11EdgeS001G016082F03AtanSeries : QI := ⟨((519270438304744995934912868514979272487708053376501702522666195893378793487256322934486641045981820766171035160948173248958241117967567716217901976419685334115 : Rat) / (9009 * 2 ^ 520)), ((519270438332868828624749862537738719951760159623545598845988861097129313891247822258358920190202614964211060052402686571647090593460235690337049147437901185949 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G016082F03AtanShifted : QI := ⟨((519270438304744995934912868514979272487708053376501702522666195893378793487256322934486641045981820766171035160948173248958241117967567716217901976419685334115 : Rat) / (9009 * 2 ^ 520)), ((519270438332868828624749862537738719951760159623545598845988861097129313891247822258358920190202614964211060052402686571647090593460235690337049147437901185949 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G016082F03AtanPositive : QI := ⟨((4582753107661392138391677974827522028426619884965841488445424043736362752555990945617016244911242632291867849249138538940139191538462433591543335005288923850483769072161624307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4582753107664074236097943367066429947811550683209779417127682031879447098992212860154768270085602383290552768072214035951053517791286005330669562111930868159918917173223124749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G016082F03AtanValue : QI := ⟨((1708645110935 : Rat) / 1099511627776), ((1708645110937 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8f04a9f28c0b35e3 : q11EdgeS001G016082F03AtanSeries.lo = N3.frac (519270438304744995934912868514979272487708053376501702522666195893378793487256322934486641045981820766171035160948173248958241117967567716217901976419685334115) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf2bb9899d9ae8f2 : q11EdgeS001G016082F03AtanSeries.hi = N3.frac (519270438332868828624749862537738719951760159623545598845988861097129313891247822258358920190202614964211060052402686571647090593460235690337049147437901185949) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F03AtanSeries_exact : atser q11EdgeS001G016082F03AtanRatio = q11EdgeS001G016082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G016082F03AtanRatio q11EdgeS001G016082F03AtanDown q11EdgeS001G016082F03AtanUp q11EdgeS001G016082F03AtanH0 q11EdgeS001G016082F03AtanP6 q11EdgeS001G016082F03AtanSeries
    q11EdgeS001G016082F03AtanDown_exact q11EdgeS001G016082F03AtanUp_exact q11EdgeS001G016082F03AtanH0_exact q11EdgeS001G016082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F03AtanDown = N3.frac (18465450985) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G016082F03AtanUp = N3.frac (9232725493) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G016082F03AtanH0 = N3.frac (1789330953525951986700778544989697013687533141375095941136773231442982409966765924459843221162402566396468001738738713368593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_447b655b6dba7681
  have hBridge7 : q11EdgeS001G016082F03AtanP6 = N3.frac (1571516798176361511148231249412175746476039561134813599084133918389156604766540272420908205627375805060698300287754150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ad03745fb2a172dd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (18465450985 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18465450985 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G016082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (18465450985 : Int) * (1789330953525951986700778544989697013687533141375095941136773231442982409966765924459843221162402566396468001738738713368593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (33040803018276779335886598083846867536248017327624909600733531286270452513458491657081447601158859314632187963227574487429718279914105 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanH0) = N3.frac (33040803018276779335886598083846867536248017327624909600733531286270452513458491657081447601158859314632187963227574487429718279914105) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18465450985 : Int) * (1571516798176361511148231249412175746476039561134813599084133918389156604766540272420908205627375805060698300287754150390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (29018766408829740869748195205465841308759094993055811490999515761190961440805566768416827760196609102523239413836335659768404541015625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanP6) = N3.frac (29018766408829740869748195205465841308759094993055811490999515761190961440805566768416827760196609102523239413836335659768404541015625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (29018766408829740869748195205465841308759094993055811490999515761190961440805566768416827760196609102523239413836335659768404541015625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (29018766408829740869748195205465841308759094993055811490999515761190961440805566768416827760196609102523239413836335659768404541015625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanP6) / (13 : Rat)) = N3.frac (29018766408829740869748195205465841308759094993055811490999515761190961440805566768416827760196609102523239413836335659768404541015625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((33040803018276779335886598083846867536248017327624909600733531286270452513458491657081447601158859314632187963227574487429718279914105 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (29018766408829740869748195205465841308759094993055811490999515761190961440805566768416827760196609102523239413836335659768404541015625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (519270438304744995934912868514979272487708053376501702522666195893378793487256322934486641045981820766171035160948173248958241117967567716217901976419685334115 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanH0) - ((q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanP6) / (13 : Rat))) = N3.frac (519270438304744995934912868514979272487708053376501702522666195893378793487256322934486641045981820766171035160948173248958241117967567716217901976419685334115) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((33040803018276779335886598083846867536248017327624909600733531286270452513458491657081447601158859314632187963227574487429718279914105 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (29018766408829740869748195205465841308759094993055811490999515761190961440805566768416827760196609102523239413836335659768404541015625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (519270438304744995934953088525221910508553524375056478178720135999039168841982848263331651718538777281712060884223805749174338327795144877442340985113532990365 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanH0) + ((q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanP6) / (13 : Rat))) = N3.frac (519270438304744995934953088525221910508553524375056478178720135999039168841982848263331651718538777281712060884223805749174338327795144877442340985113532990365) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9232725493 : Int) * 1099511627776 - (18465450985 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G016082F03AtanUp - q11EdgeS001G016082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((519270438304744995934953088525221910508553524375056478178720135999039168841982848263331651718538777281712060884223805749174338327795144877442340985113532990365 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (519270438332868828624749862537738719951760159623545598845988861097129313891247822258358920190202614964211060052402686571647090593460235690337049147437901185949 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanH0) + ((q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G016082F03AtanUp - q11EdgeS001G016082F03AtanDown)) = N3.frac (519270438332868828624749862537738719951760159623545598845988861097129313891247822258358920190202614964211060052402686571647090593460235690337049147437901185949) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G016082F03AtanSeries.lo = N3.frac (519270438304744995934912868514979272487708053376501702522666195893378793487256322934486641045981820766171035160948173248958241117967567716217901976419685334115) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f04a9f28c0b35e3
  have hBridge52 : q11EdgeS001G016082F03AtanSeries.hi = N3.frac (519270438332868828624749862537738719951760159623545598845988861097129313891247822258358920190202614964211060052402686571647090593460235690337049147437901185949) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf2bb9899d9ae8f2
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (519270438304744995934912868514979272487708053376501702522666195893378793487256322934486641045981820766171035160948173248958241117967567716217901976419685334115 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (519270438304744995934912868514979272487708053376501702522666195893378793487256322934486641045981820766171035160948173248958241117967567716217901976419685334115 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanH0) - ((q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanP6) / (13 : Rat))) = q11EdgeS001G016082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (519270438332868828624749862537738719951760159623545598845988861097129313891247822258358920190202614964211060052402686571647090593460235690337049147437901185949 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (519270438332868828624749862537738719951760159623545598845988861097129313891247822258358920190202614964211060052402686571647090593460235690337049147437901185949 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanH0) + ((q11EdgeS001G016082F03AtanDown * q11EdgeS001G016082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G016082F03AtanUp - q11EdgeS001G016082F03AtanDown)) = q11EdgeS001G016082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f313e5cfa0464d34 : q11EdgeS001G016082F03AtanShifted.lo = N3.frac (519270438304744995934912868514979272487708053376501702522666195893378793487256322934486641045981820766171035160948173248958241117967567716217901976419685334115) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e95e58f08d0503a : q11EdgeS001G016082F03AtanShifted.hi = N3.frac (519270438332868828624749862537738719951760159623545598845988861097129313891247822258358920190202614964211060052402686571647090593460235690337049147437901185949) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F03AtanShifted_exact : atanS q11EdgeS001G016082F03AtanReduced = q11EdgeS001G016082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G016082F03AtanReduced q11EdgeS001G016082F03AtanRatio q11EdgeS001G016082F03AtanIndex q11EdgeS001G016082F03AtanSeries q11EdgeS001G016082F03AtanShifted
    q11EdgeS001G016082F03AtanIndex_exact q11EdgeS001G016082F03AtanRatio_exact q11EdgeS001G016082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F03AtanSeries.lo = N3.frac (519270438304744995934912868514979272487708053376501702522666195893378793487256322934486641045981820766171035160948173248958241117967567716217901976419685334115) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f04a9f28c0b35e3
  have hBridge5 : q11EdgeS001G016082F03AtanSeries.hi = N3.frac (519270438332868828624749862537738719951760159623545598845988861097129313891247822258358920190202614964211060052402686571647090593460235690337049147437901185949) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf2bb9899d9ae8f2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (519270438304744995934912868514979272487708053376501702522666195893378793487256322934486641045981820766171035160948173248958241117967567716217901976419685334115 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (519270438304744995934912868514979272487708053376501702522666195893378793487256322934486641045981820766171035160948173248958241117967567716217901976419685334115 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G016082F03AtanSeries.lo) = N3.frac (519270438304744995934912868514979272487708053376501702522666195893378793487256322934486641045981820766171035160948173248958241117967567716217901976419685334115) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (519270438332868828624749862537738719951760159623545598845988861097129313891247822258358920190202614964211060052402686571647090593460235690337049147437901185949 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (519270438332868828624749862537738719951760159623545598845988861097129313891247822258358920190202614964211060052402686571647090593460235690337049147437901185949 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G016082F03AtanSeries.hi) = N3.frac (519270438332868828624749862537738719951760159623545598845988861097129313891247822258358920190202614964211060052402686571647090593460235690337049147437901185949) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G016082F03AtanShifted.lo = N3.frac (519270438304744995934912868514979272487708053376501702522666195893378793487256322934486641045981820766171035160948173248958241117967567716217901976419685334115) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f313e5cfa0464d34
  have hBridge17 : q11EdgeS001G016082F03AtanShifted.hi = N3.frac (519270438332868828624749862537738719951760159623545598845988861097129313891247822258358920190202614964211060052402686571647090593460235690337049147437901185949) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e95e58f08d0503a
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (519270438304744995934912868514979272487708053376501702522666195893378793487256322934486641045981820766171035160948173248958241117967567716217901976419685334115 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (519270438304744995934912868514979272487708053376501702522666195893378793487256322934486641045981820766171035160948173248958241117967567716217901976419685334115 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G016082F03AtanSeries.lo) = q11EdgeS001G016082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (519270438332868828624749862537738719951760159623545598845988861097129313891247822258358920190202614964211060052402686571647090593460235690337049147437901185949 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (519270438332868828624749862537738719951760159623545598845988861097129313891247822258358920190202614964211060052402686571647090593460235690337049147437901185949 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G016082F03AtanSeries.hi) = q11EdgeS001G016082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G016082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_002a6df0ac1807c1 : q11EdgeS001G016082F03AtanPositive.lo = N3.frac (4582753107661392138391677974827522028426619884965841488445424043736362752555990945617016244911242632291867849249138538940139191538462433591543335005288923850483769072161624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_06f36696536dc782 : q11EdgeS001G016082F03AtanPositive.hi = N3.frac (4582753107664074236097943367066429947811550683209779417127682031879447098992212860154768270085602383290552768072214035951053517791286005330669562111930868159918917173223124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082F03AtanPositive_exact : atanP q11EdgeS001G016082F03AtanMagnitude = q11EdgeS001G016082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G016082F03AtanMagnitude q11EdgeS001G016082F03AtanReduced q11EdgeS001G016082F03AtanShifted q11EdgeS001G016082F03AtanPositive
    q11EdgeS001G016082F03AtanReduced_exact q11EdgeS001G016082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F03AtanMagnitude = N3.frac (461929573074817591581) (7757751418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt7 : (1 : Int) * 7757751418750000000 < (461929573074817591581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454171821656067591580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G016082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G016082F03AtanShifted.lo = N3.frac (519270438304744995934912868514979272487708053376501702522666195893378793487256322934486641045981820766171035160948173248958241117967567716217901976419685334115) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f313e5cfa0464d34
  have hBridge24 : q11EdgeS001G016082F03AtanShifted.hi = N3.frac (519270438332868828624749862537738719951760159623545598845988861097129313891247822258358920190202614964211060052402686571647090593460235690337049147437901185949) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e95e58f08d0503a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (519270438332868828624749862537738719951760159623545598845988861097129313891247822258358920190202614964211060052402686571647090593460235690337049147437901185949 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4582753107661392138391677974827522028426619884965841488445424043736362752555990945617016244911242632291867849249138538940139191538462433591543335005288923850483769072161624307 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082F03AtanShifted.hi) = N3.frac (4582753107661392138391677974827522028426619884965841488445424043736362752555990945617016244911242632291867849249138538940139191538462433591543335005288923850483769072161624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (519270438304744995934912868514979272487708053376501702522666195893378793487256322934486641045981820766171035160948173248958241117967567716217901976419685334115 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4582753107664074236097943367066429947811550683209779417127682031879447098992212860154768270085602383290552768072214035951053517791286005330669562111930868159918917173223124749 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082F03AtanShifted.lo) = N3.frac (4582753107664074236097943367066429947811550683209779417127682031879447098992212860154768270085602383290552768072214035951053517791286005330669562111930868159918917173223124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G016082F03AtanPositive.lo = N3.frac (4582753107661392138391677974827522028426619884965841488445424043736362752555990945617016244911242632291867849249138538940139191538462433591543335005288923850483769072161624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_002a6df0ac1807c1
  have hBridge46 : q11EdgeS001G016082F03AtanPositive.hi = N3.frac (4582753107664074236097943367066429947811550683209779417127682031879447098992212860154768270085602383290552768072214035951053517791286005330669562111930868159918917173223124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06f36696536dc782
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4582753107661392138391677974827522028426619884965841488445424043736362752555990945617016244911242632291867849249138538940139191538462433591543335005288923850483769072161624307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4582753107661392138391677974827522028426619884965841488445424043736362752555990945617016244911242632291867849249138538940139191538462433591543335005288923850483769072161624307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082F03AtanShifted.hi) = q11EdgeS001G016082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4582753107664074236097943367066429947811550683209779417127682031879447098992212860154768270085602383290552768072214035951053517791286005330669562111930868159918917173223124749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4582753107664074236097943367066429947811550683209779417127682031879447098992212860154768270085602383290552768072214035951053517791286005330669562111930868159918917173223124749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082F03AtanShifted.lo) = q11EdgeS001G016082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G016082F03AtanValue_exact : atanI q11EdgeS001G016082F03AtanArgument = q11EdgeS001G016082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G016082F03AtanArgument q11EdgeS001G016082F03AtanMagnitude q11EdgeS001G016082F03AtanPositive q11EdgeS001G016082F03AtanValue
    q11EdgeS001G016082F03AtanMagnitude_exact q11EdgeS001G016082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F03AtanArgument = N3.frac (461929573074817591581) (7757751418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7757751418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757751418749999999 rfl
  have hInt7 : (0 : Int) * 7757751418750000000 ≤ (461929573074817591581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 461929573074817591581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G016082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082F03AtanPositive.lo = N3.frac (4582753107661392138391677974827522028426619884965841488445424043736362752555990945617016244911242632291867849249138538940139191538462433591543335005288923850483769072161624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_002a6df0ac1807c1
  have hBridge10 : q11EdgeS001G016082F03AtanPositive.hi = N3.frac (4582753107664074236097943367066429947811550683209779417127682031879447098992212860154768270085602383290552768072214035951053517791286005330669562111930868159918917173223124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06f36696536dc782
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1708645110935 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4582753107661392138391677974827522028426619884965841488445424043736362752555990945617016244911242632291867849249138538940139191538462433591543335005288923850483769072161624307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1712414139614472876838671457917479295485217572046501473672029986960215040012941441019496601097304707384956954329978818896319340105313284799744342062130673600112748749737951232 rfl
  have hInt13 : (4582753107661392138391677974827522028426619884965841488445424043736362752555990945617016244911242632291867849249138538940139191538462433591543335005288923850483769072161624307 : Int) * 1099511627776 < ((1708645110935 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1236583459039161333856211139954504780746755247233695595173467206557591897168029865474841425079102347792276859400540049075884486316874865801999328443138164799887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G016082F03AtanPositive.lo) = N3.frac (1708645110935) 1099511627776 := root129_rdn_cert (1708645110935 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1708645110937 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4582753107664074236097943367066429947811550683209779417127682031879447098992212860154768270085602383290552768072214035951053517791286005330669562111930868159918917173223124749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1712414155830976000600552383548141921560479042501583639208110140797869923798857937825978614102994382709885009610093247244491392712114328155339600421441758905878453218101428223 rfl
  have hInt17 : (4582753107664074236097943367066429947811550683209779417127682031879447098992212860154768270085602383290552768072214035951053517791286005330669562111930868159918917173223124749 : Int) * 1099511627776 ≤ (1708645110937 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1236583442822658210094330214323842154671493776778613429637387052719937013382113368668359412073412672467348804120425620727712433710073822446404070083827079494121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G016082F03AtanPositive.hi) = N3.frac (1708645110937) 1099511627776 := root129_rup_cert (1708645110937 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G016082F03AtanValue.lo = N3.frac (1708645110935) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G016082F03AtanValue.hi = N3.frac (1708645110937) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1708645110935 : Int) * 1099511627776 = (1708645110935 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G016082F03AtanPositive.lo) = q11EdgeS001G016082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1708645110937 : Int) * 1099511627776 = (1708645110937 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G016082F03AtanPositive.hi) = q11EdgeS001G016082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G016082F03 : EV := ⟨⟨((2600298989601 : Rat) / 549755813888), ((5200597979209 : Rat) / 1099511627776)⟩, ⟨((3904068545625 : Rat) / 2199023255552), ((3904068545627 : Rat) / 2199023255552)⟩, ⟨((1708645110935 : Rat) / 1099511627776), ((1708645110937 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G016082F03AtU_exact : edge q11EdgeS001G016082F03U q11EdgeS001G016082Y = q11EdgeS001G016082F03 := by
  refine q11Edge082_exact q11EdgeS001G016082F03U q11EdgeS001G016082Y q11EdgeS001G016082F03LogArgument q11EdgeS001G016082F03AtanArgument q11EdgeS001G016082F03LogValue q11EdgeS001G016082F03AtanValue q11EdgeS001G016082F03
    q11EdgeS001G016082F03LogArgument_exact q11EdgeS001G016082F03AtanArgument_exact q11EdgeS001G016082F03LogValue_exact q11EdgeS001G016082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082F03U = N3.frac (461929573074817591581) (78271896254945845000) := rfl
  have hBridge5 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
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
  have hInt17 : 0 < (78271896254945845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78271896254945844999 rfl
  have hInt18 : (0 : Int) * 78271896254945845000 ≤ (461929573074817591581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 461929573074817591581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G016082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15654379250989169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15654379250989168 rfl
  have hInt22 : (0 : Int) * 15654379250989169 ≤ (1551550283750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1551550283750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G016082F03LogValue.lo = N3.frac (3904068545625) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G016082F03LogValue.hi = N3.frac (3904068545627) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3904068545625 : Int) * (2199023255552 : Int) = (3904068545625 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F03LogValue.lo) = N3.frac (3904068545625) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3904068545627 : Int) * (2199023255552 : Int) = (3904068545627 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F03LogValue.hi) = N3.frac (3904068545627) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G016082F03AtanValue.lo = N3.frac (1708645110935) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G016082F03AtanValue.hi = N3.frac (1708645110937) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3904068545625 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705045290073 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F03LogValue.lo) - (1 : Rat)) = N3.frac (1705045290073) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (461929573074817591581 : Int) * (1705045290073 : Int) * (172121720120779408653355581440000 : Int) = (787610842916649410968789387675413 : Int) * 78271896254945845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F03LogValue.lo) - (1 : Rat))) = N3.frac (787610842916649410968789387675413) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1551550283750000 : Int) * (1708645110935 : Int) * (1075760750754871304083472384 : Int) = (165690550418703092362890625 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G016082Y * q11EdgeS001G016082F03AtanValue.lo) = N3.frac (165690550418703092362890625) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172121720120779408653355581440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((787610842916649410968789387675413 : Int) * 1075760750754871304083472384 + (165690550418703092362890625 : Int) * 172121720120779408653355581440000) * (172121720120779408653355581440000 : Int) = (814121330983641905746851887675413 : Int) * 172121720120779408653355581440000 * 1075760750754871304083472384 := rfl
  have hBridge57 : ((q11EdgeS001G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082F03AtanValue.lo)) = N3.frac (814121330983641905746851887675413) (172121720120779408653355581440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3904068545627 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705045290075 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F03LogValue.hi) - (1 : Rat)) = N3.frac (1705045290075) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6884868804831176346134223257600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (461929573074817591581 : Int) * (1705045290075 : Int) * (6884868804831176346134223257600 : Int) = (31504433716702930804597560914343 : Int) * 78271896254945845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F03LogValue.hi) - (1 : Rat))) = N3.frac (31504433716702930804597560914343) (6884868804831176346134223257600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1551550283750000 : Int) * (1708645110937 : Int) * (1075760750754871304083472384 : Int) = (165690550418897036148359375 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G016082Y * q11EdgeS001G016082F03AtanValue.hi) = N3.frac (165690550418897036148359375) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6884868804831176346134223257600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6884868804831176346134223257600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31504433716702930804597560914343 : Int) * 1075760750754871304083472384 + (165690550418897036148359375 : Int) * 6884868804831176346134223257600) * (6884868804831176346134223257600 : Int) = (32564853239383871835947060914343 : Int) * 6884868804831176346134223257600 * 1075760750754871304083472384 := rfl
  have hBridge77 : ((q11EdgeS001G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082F03AtanValue.hi)) = N3.frac (32564853239383871835947060914343) (6884868804831176346134223257600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172121720120779408653355581440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5200597979202 : Int) * 172121720120779408653355581440000 ≤ (814121330983641905746851887675413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90159004554299052359923152191488 rfl
  have hInt80 : (814121330983641905746851887675413 : Int) * 1099511627776 < ((5200597979202 : Int)+1) * 172121720120779408653355581440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81962715566480356293432429248511 rfl
  have hBridge81 : (rdn ((q11EdgeS001G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082F03AtanValue.lo))) = N3.frac (5200597979202) 1099511627776 := root129_rdn_cert (5200597979202 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6884868804831176346134223257600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5200597979209 : Int)-1) * 6884868804831176346134223257600 < (32564853239383871835947060914343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4293660360383960287024007610367 rfl
  have hInt84 : (32564853239383871835947060914343 : Int) * 1099511627776 ≤ (5200597979209 : Int) * 6884868804831176346134223257600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2591208444447216059110215647232 rfl
  have hBridge85 : (rup ((q11EdgeS001G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082F03AtanValue.hi))) = N3.frac (5200597979209) 1099511627776 := root129_rup_cert (5200597979209 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G016082F03.g.lo = N3.frac (2600298989601) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5200597979202 : Int) * 549755813888 = (2600298989601 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082F03AtanValue.lo))) = q11EdgeS001G016082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G016082F03.g.hi = N3.frac (5200597979209) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5200597979209 : Int) * 1099511627776 = (5200597979209 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G016082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082F03AtanValue.hi))) = q11EdgeS001G016082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G016082F03.l.lo = N3.frac (3904068545625) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3904068545625 : Int) * 2199023255552 = (3904068545625 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F03LogValue.lo) = q11EdgeS001G016082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G016082F03.l.hi = N3.frac (3904068545627) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3904068545627 : Int) * 2199023255552 = (3904068545627 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082F03LogValue.hi) = q11EdgeS001G016082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G016082F03.a.lo = N3.frac (1708645110935) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1708645110935 : Int) * 1099511627776 = (1708645110935 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G016082F03AtanValue.lo = q11EdgeS001G016082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G016082F03.a.hi = N3.frac (1708645110937) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1708645110937 : Int) * 1099511627776 = (1708645110937 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G016082F03AtanValue.hi = q11EdgeS001G016082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G016082F03_exact : edge (q11EdgeS001G016082X + frequencyEdge 3) q11EdgeS001G016082Y = q11EdgeS001G016082F03 := by
  rw [q11EdgeS001G016082F03U_exact]
  exact q11EdgeS001G016082F03AtU_exact

end Li2Lean.P0.Q11Data
end
