/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G028.Coordinates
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
def q11EdgeS001G028082F04U : Rat := ((34592145065105152881581 : Rat) / 5013827087476470845000)
def q11EdgeS001G028082F04LogArgument : Rat := ((1196979053352455585483638994224034787809059561 : Rat) / 25138462063112790426880581496135014025000000)
def q11EdgeS001G028082F04AtanArgument : Rat := ((34592145065105152881581 : Rat) / 602123863650000000000)
theorem q11EdgeS001G028082F04U_exact : q11EdgeS001G028082X + frequencyEdge 4 = q11EdgeS001G028082F04U := by
  have hBridge1 : q11EdgeS001G028082X = N3.frac (12029923171461034079081) (5013827087476470845000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029923171461034079081 : Int) * 2 + (9 : Int) * 5013827087476470845000) * (5013827087476470845000 : Int) = (34592145065105152881581 : Int) * 5013827087476470845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G028082X + frequencyEdge 4) = N3.frac (34592145065105152881581) (5013827087476470845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G028082F04U = N3.frac (34592145065105152881581) (5013827087476470845000) := rfl
  have hInt9 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34592145065105152881581 : Int) * 5013827087476470845000 = (34592145065105152881581 : Int) * 5013827087476470845000 := rfl
  have hBridge12 : (q11EdgeS001G028082X + frequencyEdge 4) = q11EdgeS001G028082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G028082F04LogArgument_exact : q11EdgeS001G028082F04U ^ 2 + q11EdgeS001G028082Y ^ 2 = q11EdgeS001G028082F04LogArgument := by
  have hBridge1 : q11EdgeS001G028082F04U = N3.frac (34592145065105152881581) (5013827087476470845000) := rfl
  have hInt2 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34592145065105152881581 : Int) * (34592145065105152881581 : Int) * (25138462063112790426880581496135014025000000 : Int) = (1196616500205278781692316494224034787809059561 : Int) * 5013827087476470845000 * 5013827087476470845000 := rfl
  have hBridge6 : (q11EdgeS001G028082F04U * q11EdgeS001G028082F04U) = N3.frac (1196616500205278781692316494224034787809059561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F04U ^ 2) = (q11EdgeS001G028082F04U * q11EdgeS001G028082F04U) := pow_two q11EdgeS001G028082F04U
  have hBridge8 : (q11EdgeS001G028082F04U ^ 2) = N3.frac (1196616500205278781692316494224034787809059561) (25138462063112790426880581496135014025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
  have hInt10 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1005538482524511617075223259845400561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (120424772730000000 : Int) * (120424772730000000 : Int) * (1005538482524511617075223259845400561 : Int) = (14502125887072151652900000000000000 : Int) * 1002765417495294169 * 1002765417495294169 := rfl
  have hBridge14 : (q11EdgeS001G028082Y * q11EdgeS001G028082Y) = N3.frac (14502125887072151652900000000000000) (1005538482524511617075223259845400561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G028082Y ^ 2) = (q11EdgeS001G028082Y * q11EdgeS001G028082Y) := pow_two q11EdgeS001G028082Y
  have hBridge16 : (q11EdgeS001G028082Y ^ 2) = N3.frac (14502125887072151652900000000000000) (1005538482524511617075223259845400561) := hBridge15.trans hBridge14
  have hInt17 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1005538482524511617075223259845400561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1196616500205278781692316494224034787809059561 : Int) * 1005538482524511617075223259845400561 + (14502125887072151652900000000000000 : Int) * 25138462063112790426880581496135014025000000) * (25138462063112790426880581496135014025000000 : Int) = (1196979053352455585483638994224034787809059561 : Int) * 25138462063112790426880581496135014025000000 * 1005538482524511617075223259845400561 := rfl
  have hBridge21 : ((q11EdgeS001G028082F04U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = N3.frac (1196979053352455585483638994224034787809059561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G028082F04LogArgument = N3.frac (1196979053352455585483638994224034787809059561) (25138462063112790426880581496135014025000000) := rfl
  have hInt23 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1196979053352455585483638994224034787809059561 : Int) * 25138462063112790426880581496135014025000000 = (1196979053352455585483638994224034787809059561 : Int) * 25138462063112790426880581496135014025000000 := rfl
  have hBridge26 : ((q11EdgeS001G028082F04U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = q11EdgeS001G028082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G028082F04AtanArgument_exact : q11EdgeS001G028082F04U / q11EdgeS001G028082Y = q11EdgeS001G028082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G028082F04U = N3.frac (34592145065105152881581) (5013827087476470845000) := rfl
  have hBridge2 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (120424772730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34592145065105152881581 : Int) * 1002765417495294169 * (602123863650000000000 : Int) = (34592145065105152881581 : Int) * 5013827087476470845000 * (120424772730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G028082F04U / q11EdgeS001G028082Y) = N3.frac (34592145065105152881581) (602123863650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G028082F04AtanArgument = N3.frac (34592145065105152881581) (602123863650000000000) := rfl
  have hInt10 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34592145065105152881581 : Int) * 602123863650000000000 = (34592145065105152881581 : Int) * 602123863650000000000 := rfl
  have hBridge13 : (q11EdgeS001G028082F04U / q11EdgeS001G028082Y) = q11EdgeS001G028082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G028082F04LogK : Int := 6
def q11EdgeS001G028082F04LogDown : Rat := ((51126694577 : Rat) / 68719476736)
def q11EdgeS001G028082F04LogUp : Rat := ((818027113233 : Rat) / 1099511627776)
def q11EdgeS001G028082F04LogY : Rat := ((-17592782159 : Rat) / 119846171313)
theorem q11EdgeS001G028082F04LogK_exact : logRed q11EdgeS001G028082F04LogArgument = q11EdgeS001G028082F04LogK := by
  have hBridge1 : q11EdgeS001G028082F04LogArgument = N3.frac (1196979053352455585483638994224034787809059561) (25138462063112790426880581496135014025000000) := rfl
  have hInt2 : (25138462063112790426880581496135014025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7922825643587321050240618732457673369878041 : Int) * 1196979053352455585483638994224034787809059561 + (-377248867290627506341791346812668875432867179 : Int) * 25138462063112790426880581496135014025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G028082F04LogArgument.num = (1196979053352455585483638994224034787809059561 : Int) ∧ q11EdgeS001G028082F04LogArgument.den = (25138462063112790426880581496135014025000000 : Nat) := N3.canonical hInt2 (7922825643587321050240618732457673369878041) (-377248867290627506341791346812668875432867179) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1196979053352455585483638994224034787809059561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1196979053352455585483638994224034787809059561 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1196979053352455585483638994224034787809059561 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25138462063112790426880581496135014025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25138462063112790426880581496135014025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25138462063112790426880581496135014025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (804430786019609293660178607876320448800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1196979053352455585483638994224034787809059561 : Int) * 1 * (804430786019609293660178607876320448800000000 : Int) = (1196979053352455585483638994224034787809059561 : Int) * 25138462063112790426880581496135014025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G028082F04LogArgument / pow2z (5 : Int)) = N3.frac (1196979053352455585483638994224034787809059561) (804430786019609293660178607876320448800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (804430786019609293660178607876320448800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 804430786019609293660178607876320448799999999 rfl
  have hInt41 : (4 : Int) * 804430786019609293660178607876320448800000000 < (1196979053352455585483638994224034787809059561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373214015978929581810202551166822568227178682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G028082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G028082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G028082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1196979053352455585483638994224034787809059561 : Int) - (Nat.log2 25138462063112790426880581496135014025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G028082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G028082F04LogDown_exact : rdn (q11EdgeS001G028082F04LogArgument / pow2z q11EdgeS001G028082F04LogK) = q11EdgeS001G028082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G028082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G028082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F04LogArgument = N3.frac (1196979053352455585483638994224034787809059561) (25138462063112790426880581496135014025000000) := rfl
  have hInt10 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1608861572039218587320357215752640897600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1196979053352455585483638994224034787809059561 : Int) * 1 * (1608861572039218587320357215752640897600000000 : Int) = (1196979053352455585483638994224034787809059561 : Int) * 25138462063112790426880581496135014025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F04LogArgument / pow2z q11EdgeS001G028082F04LogK) = N3.frac (1196979053352455585483638994224034787809059561) (1608861572039218587320357215752640897600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1608861572039218587320357215752640897600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818027113232 : Int) * 1608861572039218587320357215752640897600000000 ≤ (1196979053352455585483638994224034787809059561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194602167150095166042121922320521551645966336 rfl
  have hInt18 : (1196979053352455585483638994224034787809059561 : Int) * 1099511627776 < ((818027113232 : Int)+1) * 1608861572039218587320357215752640897600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1414259404889123421278235293432119345954033663 rfl
  have hBridge19 : (rdn (q11EdgeS001G028082F04LogArgument / pow2z q11EdgeS001G028082F04LogK)) = N3.frac (818027113232) 1099511627776 := root129_rdn_cert (818027113232 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082F04LogDown = N3.frac (51126694577) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818027113232 : Int) * 68719476736 = (51126694577 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G028082F04LogArgument / pow2z q11EdgeS001G028082F04LogK)) = q11EdgeS001G028082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082F04LogUp_exact : rup (q11EdgeS001G028082F04LogArgument / pow2z q11EdgeS001G028082F04LogK) = q11EdgeS001G028082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G028082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G028082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F04LogArgument = N3.frac (1196979053352455585483638994224034787809059561) (25138462063112790426880581496135014025000000) := rfl
  have hInt10 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1608861572039218587320357215752640897600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1196979053352455585483638994224034787809059561 : Int) * 1 * (1608861572039218587320357215752640897600000000 : Int) = (1196979053352455585483638994224034787809059561 : Int) * 25138462063112790426880581496135014025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F04LogArgument / pow2z q11EdgeS001G028082F04LogK) = N3.frac (1196979053352455585483638994224034787809059561) (1608861572039218587320357215752640897600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1608861572039218587320357215752640897600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818027113233 : Int)-1) * 1608861572039218587320357215752640897600000000 < (1196979053352455585483638994224034787809059561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194602167150095166042121922320521551645966335 rfl
  have hInt18 : (1196979053352455585483638994224034787809059561 : Int) * 1099511627776 ≤ (818027113233 : Int) * 1608861572039218587320357215752640897600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1414259404889123421278235293432119345954033664 rfl
  have hBridge19 : (rup (q11EdgeS001G028082F04LogArgument / pow2z q11EdgeS001G028082F04LogK)) = N3.frac (818027113233) 1099511627776 := root129_rup_cert (818027113233 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082F04LogUp = N3.frac (818027113233) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818027113233 : Int) * 1099511627776 = (818027113233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G028082F04LogArgument / pow2z q11EdgeS001G028082F04LogK)) = q11EdgeS001G028082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082F04LogY_exact : logCoordinate q11EdgeS001G028082F04LogDown = q11EdgeS001G028082F04LogY := by
  have hBridge1 : q11EdgeS001G028082F04LogDown = N3.frac (51126694577) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((51126694577 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-17592782159 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS001G028082F04LogDown - (1 : Rat)) = N3.frac (-17592782159) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((51126694577 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (119846171313 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS001G028082F04LogDown + (1 : Rat)) = N3.frac (119846171313) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-17592782159 : Int) * 68719476736 * (119846171313 : Int) = (-17592782159 : Int) * 68719476736 * (119846171313 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G028082F04LogDown - (1 : Rat)) / (q11EdgeS001G028082F04LogDown + (1 : Rat))) = N3.frac (-17592782159) (119846171313) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G028082F04LogDown = ((q11EdgeS001G028082F04LogDown - (1 : Rat)) / (q11EdgeS001G028082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G028082F04LogDown = N3.frac (-17592782159) (119846171313) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G028082F04LogY = N3.frac (-17592782159) (119846171313) := rfl
  have hInt23 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-17592782159 : Int) * 119846171313 = (-17592782159 : Int) * 119846171313 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G028082F04LogDown = q11EdgeS001G028082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G028082F04LogH0 : Rat := ((237056235712622596825170994233342563491123722051803246099231933951148676615482666489974535166584972999383191220108 : Rat) / 235343589317152950853353606210765281747936857613406076232070229445851427563659923955287452150797944835972598976865)
def q11EdgeS001G028082F04LogH1 : Rat := ((5533483950182170508284908721899063913850098144171042166832267482174828667317254769815867403 : Rat) / 16385286673625178695405900652261996687382266519247346810892111579188961727046046083503395585)
def q11EdgeS001G028082F04LogH2 : Rat := ((231729689654901905600772586524979686148830422403437992244222225027168 : Rat) / 1140790026003529461643644548888697977914381646786877871225104862050465)
def q11EdgeS001G028082F04LogH3 : Rat := ((2307990564157187019337992979410166108309508215 : Rat) / 15885005973364559988199066636253982017328617997)
def q11EdgeS001G028082F04LogH4 : Rat := ((17864411824342293766132 : Rat) / 157994152562234385583659)
def q11EdgeS001G028082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082F04LogP1 : Rat := ((309505984094028701281 : Rat) / 14363104778384944143969)
def q11EdgeS001G028082F04LogP2 : Rat := ((95793954190013147437277327672591531040961 : Rat) / 206298778874864415431156709561740026199072961)
def q11EdgeS001G028082F04LogP3 : Rat := ((29648802061838323273570142136038232172579242654004960844171041 : Rat) / 2963090976632544056217258568542072669907484796849033431753519122209)
def q11EdgeS001G028082F04LogP4 : Rat := ((9176481659358337446108520623642811847504846513353354193771274810518004404259803521 : Rat) / 42559186165260204403651690005875316071122770179863238469849640465425874615704015801307521)
def q11EdgeS001G028082F04LogP5 : Rat := ((2840175986500507692620244956261796667018183246136319967447562000249296292853521593414157093191861010401 : Rat) / 611282050174423248969749626521468264280355474320535262940442154404808902762753049234512862729345311262266490849)
def q11EdgeS001G028082F04LogP6 : Rat := ((879051463702068409324124179893075920198770540723150087109976572911929145780349297286081087654949557047540517351466463023681 : Rat) / 8779908135801203746199703102867168377418104504946138036542692446074811332406357007665339072805641825677024481602222205692621877039681)
theorem q11EdgeS001G028082F04LogH6_exact : hsum (q11EdgeS001G028082F04LogY ^ 2) 6 0 = q11EdgeS001G028082F04LogH6 := by
  have hBridge1 : q11EdgeS001G028082F04LogY = N3.frac (-17592782159) (119846171313) := rfl
  have hInt2 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17592782159 : Int) * (-17592782159 : Int) * (14363104778384944143969 : Int) = (309505984094028701281 : Int) * 119846171313 * 119846171313 := rfl
  have hBridge6 : (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) = N3.frac (309505984094028701281) (14363104778384944143969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F04LogY ^ 2) = (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) := pow_two q11EdgeS001G028082F04LogY
  have hBridge8 : (q11EdgeS001G028082F04LogY ^ 2) = N3.frac (309505984094028701281) (14363104778384944143969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G028082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G028082F04LogH5_exact : hsum (q11EdgeS001G028082F04LogY ^ 2) 5 1 = q11EdgeS001G028082F04LogH5 := by
  have hBridge1 : q11EdgeS001G028082F04LogY = N3.frac (-17592782159) (119846171313) := rfl
  have hInt2 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17592782159 : Int) * (-17592782159 : Int) * (14363104778384944143969 : Int) = (309505984094028701281 : Int) * 119846171313 * 119846171313 := rfl
  have hBridge6 : (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) = N3.frac (309505984094028701281) (14363104778384944143969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F04LogY ^ 2) = (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) := pow_two q11EdgeS001G028082F04LogY
  have hBridge8 : (q11EdgeS001G028082F04LogY ^ 2) = N3.frac (309505984094028701281) (14363104778384944143969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (309505984094028701281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14363104778384944143969 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G028082F04LogY ^ 2) * q11EdgeS001G028082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082F04LogY ^ 2) * q11EdgeS001G028082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082F04LogY ^ 2) * q11EdgeS001G028082F04LogH6)) = q11EdgeS001G028082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F04LogY ^ 2) 5 0 q11EdgeS001G028082F04LogH6 q11EdgeS001G028082F04LogH5 q11EdgeS001G028082F04LogH6_exact hBridge32
theorem q11EdgeS001G028082F04LogH4_exact : hsum (q11EdgeS001G028082F04LogY ^ 2) 4 2 = q11EdgeS001G028082F04LogH4 := by
  have hBridge1 : q11EdgeS001G028082F04LogY = N3.frac (-17592782159) (119846171313) := rfl
  have hInt2 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17592782159 : Int) * (-17592782159 : Int) * (14363104778384944143969 : Int) = (309505984094028701281 : Int) * 119846171313 * 119846171313 := rfl
  have hBridge6 : (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) = N3.frac (309505984094028701281) (14363104778384944143969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F04LogY ^ 2) = (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) := pow_two q11EdgeS001G028082F04LogY
  have hBridge8 : (q11EdgeS001G028082F04LogY ^ 2) = N3.frac (309505984094028701281) (14363104778384944143969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F04LogH4 = N3.frac (17864411824342293766132) (157994152562234385583659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157994152562234385583659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (309505984094028701281 : Int) * (1 : Int) * (157994152562234385583659 : Int) = (309505984094028701281 : Int) * 14363104778384944143969 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G028082F04LogY ^ 2) * q11EdgeS001G028082F04LogH5) = N3.frac (309505984094028701281) (157994152562234385583659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157994152562234385583659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (157994152562234385583659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 157994152562234385583659 + (309505984094028701281 : Int) * 9) * (157994152562234385583659 : Int) = (17864411824342293766132 : Int) * 9 * 157994152562234385583659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082F04LogY ^ 2) * q11EdgeS001G028082F04LogH5)) = N3.frac (17864411824342293766132) (157994152562234385583659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (157994152562234385583659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (157994152562234385583659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17864411824342293766132 : Int) * 157994152562234385583659 = (17864411824342293766132 : Int) * 157994152562234385583659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082F04LogY ^ 2) * q11EdgeS001G028082F04LogH5)) = q11EdgeS001G028082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F04LogY ^ 2) 4 1 q11EdgeS001G028082F04LogH5 q11EdgeS001G028082F04LogH4 q11EdgeS001G028082F04LogH5_exact hBridge32
theorem q11EdgeS001G028082F04LogH3_exact : hsum (q11EdgeS001G028082F04LogY ^ 2) 3 3 = q11EdgeS001G028082F04LogH3 := by
  have hBridge1 : q11EdgeS001G028082F04LogY = N3.frac (-17592782159) (119846171313) := rfl
  have hInt2 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17592782159 : Int) * (-17592782159 : Int) * (14363104778384944143969 : Int) = (309505984094028701281 : Int) * 119846171313 * 119846171313 := rfl
  have hBridge6 : (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) = N3.frac (309505984094028701281) (14363104778384944143969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F04LogY ^ 2) = (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) := pow_two q11EdgeS001G028082F04LogY
  have hBridge8 : (q11EdgeS001G028082F04LogY ^ 2) = N3.frac (309505984094028701281) (14363104778384944143969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F04LogH3 = N3.frac (2307990564157187019337992979410166108309508215) (15885005973364559988199066636253982017328617997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F04LogH4 = N3.frac (17864411824342293766132) (157994152562234385583659) := rfl
  have hInt19 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (157994152562234385583659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2269286567623508569742723805179140288189802571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (309505984094028701281 : Int) * (17864411824342293766132 : Int) * (2269286567623508569742723805179140288189802571 : Int) = (5529142361954064227895596318717974302815092 : Int) * 14363104778384944143969 * 157994152562234385583659 := rfl
  have hBridge23 : ((q11EdgeS001G028082F04LogY ^ 2) * q11EdgeS001G028082F04LogH4) = N3.frac (5529142361954064227895596318717974302815092) (2269286567623508569742723805179140288189802571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2269286567623508569742723805179140288189802571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15885005973364559988199066636253982017328617997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2269286567623508569742723805179140288189802571 + (5529142361954064227895596318717974302815092 : Int) * 7) * (15885005973364559988199066636253982017328617997 : Int) = (2307990564157187019337992979410166108309508215 : Int) * 7 * 2269286567623508569742723805179140288189802571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082F04LogY ^ 2) * q11EdgeS001G028082F04LogH4)) = N3.frac (2307990564157187019337992979410166108309508215) (15885005973364559988199066636253982017328617997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15885005973364559988199066636253982017328617997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15885005973364559988199066636253982017328617997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2307990564157187019337992979410166108309508215 : Int) * 15885005973364559988199066636253982017328617997 = (2307990564157187019337992979410166108309508215 : Int) * 15885005973364559988199066636253982017328617997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082F04LogY ^ 2) * q11EdgeS001G028082F04LogH4)) = q11EdgeS001G028082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F04LogY ^ 2) 3 2 q11EdgeS001G028082F04LogH4 q11EdgeS001G028082F04LogH3 q11EdgeS001G028082F04LogH4_exact hBridge32
theorem q11EdgeS001G028082F04LogH2_exact : hsum (q11EdgeS001G028082F04LogY ^ 2) 2 4 = q11EdgeS001G028082F04LogH2 := by
  have hBridge1 : q11EdgeS001G028082F04LogY = N3.frac (-17592782159) (119846171313) := rfl
  have hInt2 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17592782159 : Int) * (-17592782159 : Int) * (14363104778384944143969 : Int) = (309505984094028701281 : Int) * 119846171313 * 119846171313 := rfl
  have hBridge6 : (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) = N3.frac (309505984094028701281) (14363104778384944143969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F04LogY ^ 2) = (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) := pow_two q11EdgeS001G028082F04LogY
  have hBridge8 : (q11EdgeS001G028082F04LogY ^ 2) = N3.frac (309505984094028701281) (14363104778384944143969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F04LogH2 = N3.frac (231729689654901905600772586524979686148830422403437992244222225027168) (1140790026003529461643644548888697977914381646786877871225104862050465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F04LogH3 = N3.frac (2307990564157187019337992979410166108309508215) (15885005973364559988199066636253982017328617997) := rfl
  have hInt19 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15885005973364559988199066636253982017328617997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (228158005200705892328728909777739595582876329357375574245020972410093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (309505984094028701281 : Int) * (2307990564157187019337992979410166108309508215 : Int) * (228158005200705892328728909777739595582876329357375574245020972410093 : Int) = (714336890839202654408735349448018113190818609212483599840250523415 : Int) * 14363104778384944143969 * 15885005973364559988199066636253982017328617997 := rfl
  have hBridge23 : ((q11EdgeS001G028082F04LogY ^ 2) * q11EdgeS001G028082F04LogH3) = N3.frac (714336890839202654408735349448018113190818609212483599840250523415) (228158005200705892328728909777739595582876329357375574245020972410093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (228158005200705892328728909777739595582876329357375574245020972410093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1140790026003529461643644548888697977914381646786877871225104862050465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 228158005200705892328728909777739595582876329357375574245020972410093 + (714336890839202654408735349448018113190818609212483599840250523415 : Int) * 5) * (1140790026003529461643644548888697977914381646786877871225104862050465 : Int) = (231729689654901905600772586524979686148830422403437992244222225027168 : Int) * 5 * 228158005200705892328728909777739595582876329357375574245020972410093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082F04LogY ^ 2) * q11EdgeS001G028082F04LogH3)) = N3.frac (231729689654901905600772586524979686148830422403437992244222225027168) (1140790026003529461643644548888697977914381646786877871225104862050465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1140790026003529461643644548888697977914381646786877871225104862050465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1140790026003529461643644548888697977914381646786877871225104862050465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231729689654901905600772586524979686148830422403437992244222225027168 : Int) * 1140790026003529461643644548888697977914381646786877871225104862050465 = (231729689654901905600772586524979686148830422403437992244222225027168 : Int) * 1140790026003529461643644548888697977914381646786877871225104862050465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082F04LogY ^ 2) * q11EdgeS001G028082F04LogH3)) = q11EdgeS001G028082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F04LogY ^ 2) 2 3 q11EdgeS001G028082F04LogH3 q11EdgeS001G028082F04LogH2 q11EdgeS001G028082F04LogH3_exact hBridge32
theorem q11EdgeS001G028082F04LogH1_exact : hsum (q11EdgeS001G028082F04LogY ^ 2) 1 5 = q11EdgeS001G028082F04LogH1 := by
  have hBridge1 : q11EdgeS001G028082F04LogY = N3.frac (-17592782159) (119846171313) := rfl
  have hInt2 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17592782159 : Int) * (-17592782159 : Int) * (14363104778384944143969 : Int) = (309505984094028701281 : Int) * 119846171313 * 119846171313 := rfl
  have hBridge6 : (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) = N3.frac (309505984094028701281) (14363104778384944143969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F04LogY ^ 2) = (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) := pow_two q11EdgeS001G028082F04LogY
  have hBridge8 : (q11EdgeS001G028082F04LogY ^ 2) = N3.frac (309505984094028701281) (14363104778384944143969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F04LogH1 = N3.frac (5533483950182170508284908721899063913850098144171042166832267482174828667317254769815867403) (16385286673625178695405900652261996687382266519247346810892111579188961727046046083503395585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F04LogH2 = N3.frac (231729689654901905600772586524979686148830422403437992244222225027168) (1140790026003529461643644548888697977914381646786877871225104862050465) := rfl
  have hInt19 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1140790026003529461643644548888697977914381646786877871225104862050465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16385286673625178695405900652261996687382266519247346810892111579188961727046046083503395585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (309505984094028701281 : Int) * (231729689654901905600772586524979686148830422403437992244222225027168 : Int) * (16385286673625178695405900652261996687382266519247346810892111579188961727046046083503395585 : Int) = (71721725640444276482941837811731684722675971088593229868230289111841424968572741981402208 : Int) * 14363104778384944143969 * 1140790026003529461643644548888697977914381646786877871225104862050465 := rfl
  have hBridge23 : ((q11EdgeS001G028082F04LogY ^ 2) * q11EdgeS001G028082F04LogH2) = N3.frac (71721725640444276482941837811731684722675971088593229868230289111841424968572741981402208) (16385286673625178695405900652261996687382266519247346810892111579188961727046046083503395585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16385286673625178695405900652261996687382266519247346810892111579188961727046046083503395585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16385286673625178695405900652261996687382266519247346810892111579188961727046046083503395585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16385286673625178695405900652261996687382266519247346810892111579188961727046046083503395585 + (71721725640444276482941837811731684722675971088593229868230289111841424968572741981402208 : Int) * 3) * (16385286673625178695405900652261996687382266519247346810892111579188961727046046083503395585 : Int) = (5533483950182170508284908721899063913850098144171042166832267482174828667317254769815867403 : Int) * 3 * 16385286673625178695405900652261996687382266519247346810892111579188961727046046083503395585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082F04LogY ^ 2) * q11EdgeS001G028082F04LogH2)) = N3.frac (5533483950182170508284908721899063913850098144171042166832267482174828667317254769815867403) (16385286673625178695405900652261996687382266519247346810892111579188961727046046083503395585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16385286673625178695405900652261996687382266519247346810892111579188961727046046083503395585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16385286673625178695405900652261996687382266519247346810892111579188961727046046083503395585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5533483950182170508284908721899063913850098144171042166832267482174828667317254769815867403 : Int) * 16385286673625178695405900652261996687382266519247346810892111579188961727046046083503395585 = (5533483950182170508284908721899063913850098144171042166832267482174828667317254769815867403 : Int) * 16385286673625178695405900652261996687382266519247346810892111579188961727046046083503395585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082F04LogY ^ 2) * q11EdgeS001G028082F04LogH2)) = q11EdgeS001G028082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F04LogY ^ 2) 1 4 q11EdgeS001G028082F04LogH2 q11EdgeS001G028082F04LogH1 q11EdgeS001G028082F04LogH2_exact hBridge32
theorem q11EdgeS001G028082F04LogH0_exact : hsum (q11EdgeS001G028082F04LogY ^ 2) 0 6 = q11EdgeS001G028082F04LogH0 := by
  have hBridge1 : q11EdgeS001G028082F04LogY = N3.frac (-17592782159) (119846171313) := rfl
  have hInt2 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17592782159 : Int) * (-17592782159 : Int) * (14363104778384944143969 : Int) = (309505984094028701281 : Int) * 119846171313 * 119846171313 := rfl
  have hBridge6 : (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) = N3.frac (309505984094028701281) (14363104778384944143969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F04LogY ^ 2) = (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) := pow_two q11EdgeS001G028082F04LogY
  have hBridge8 : (q11EdgeS001G028082F04LogY ^ 2) = N3.frac (309505984094028701281) (14363104778384944143969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F04LogH0 = N3.frac (237056235712622596825170994233342563491123722051803246099231933951148676615482666489974535166584972999383191220108) (235343589317152950853353606210765281747936857613406076232070229445851427563659923955287452150797944835972598976865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F04LogH1 = N3.frac (5533483950182170508284908721899063913850098144171042166832267482174828667317254769815867403) (16385286673625178695405900652261996687382266519247346810892111579188961727046046083503395585) := rfl
  have hInt19 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16385286673625178695405900652261996687382266519247346810892111579188961727046046083503395585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (235343589317152950853353606210765281747936857613406076232070229445851427563659923955287452150797944835972598976865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (309505984094028701281 : Int) * (5533483950182170508284908721899063913850098144171042166832267482174828667317254769815867403 : Int) * (235343589317152950853353606210765281747936857613406076232070229445851427563659923955287452150797944835972598976865 : Int) = (1712646395469645971817388022577281743186864438397169867161704505297249051822742534687083015787028163410592243243 : Int) * 14363104778384944143969 * 16385286673625178695405900652261996687382266519247346810892111579188961727046046083503395585 := rfl
  have hBridge23 : ((q11EdgeS001G028082F04LogY ^ 2) * q11EdgeS001G028082F04LogH1) = N3.frac (1712646395469645971817388022577281743186864438397169867161704505297249051822742534687083015787028163410592243243) (235343589317152950853353606210765281747936857613406076232070229445851427563659923955287452150797944835972598976865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (235343589317152950853353606210765281747936857613406076232070229445851427563659923955287452150797944835972598976865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (235343589317152950853353606210765281747936857613406076232070229445851427563659923955287452150797944835972598976865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 235343589317152950853353606210765281747936857613406076232070229445851427563659923955287452150797944835972598976865 + (1712646395469645971817388022577281743186864438397169867161704505297249051822742534687083015787028163410592243243 : Int) * 1) * (235343589317152950853353606210765281747936857613406076232070229445851427563659923955287452150797944835972598976865 : Int) = (237056235712622596825170994233342563491123722051803246099231933951148676615482666489974535166584972999383191220108 : Int) * 1 * 235343589317152950853353606210765281747936857613406076232070229445851427563659923955287452150797944835972598976865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082F04LogY ^ 2) * q11EdgeS001G028082F04LogH1)) = N3.frac (237056235712622596825170994233342563491123722051803246099231933951148676615482666489974535166584972999383191220108) (235343589317152950853353606210765281747936857613406076232070229445851427563659923955287452150797944835972598976865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (235343589317152950853353606210765281747936857613406076232070229445851427563659923955287452150797944835972598976865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (235343589317152950853353606210765281747936857613406076232070229445851427563659923955287452150797944835972598976865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (237056235712622596825170994233342563491123722051803246099231933951148676615482666489974535166584972999383191220108 : Int) * 235343589317152950853353606210765281747936857613406076232070229445851427563659923955287452150797944835972598976865 = (237056235712622596825170994233342563491123722051803246099231933951148676615482666489974535166584972999383191220108 : Int) * 235343589317152950853353606210765281747936857613406076232070229445851427563659923955287452150797944835972598976865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082F04LogY ^ 2) * q11EdgeS001G028082F04LogH1)) = q11EdgeS001G028082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F04LogY ^ 2) 0 5 q11EdgeS001G028082F04LogH1 q11EdgeS001G028082F04LogH0 q11EdgeS001G028082F04LogH1_exact hBridge32
theorem q11EdgeS001G028082F04LogP0_exact : (q11EdgeS001G028082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G028082F04LogP0 := by
  have hBridge1 : q11EdgeS001G028082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G028082F04LogP1_exact : (q11EdgeS001G028082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G028082F04LogP1 := by
  have hBridge1 : q11EdgeS001G028082F04LogP1 = N3.frac (309505984094028701281) (14363104778384944143969) := rfl
  have hBridge2 : q11EdgeS001G028082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082F04LogY = N3.frac (-17592782159) (119846171313) := rfl
  have hInt4 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17592782159 : Int) * (-17592782159 : Int) * (14363104778384944143969 : Int) = (309505984094028701281 : Int) * 119846171313 * 119846171313 := rfl
  have hBridge8 : (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) = N3.frac (309505984094028701281) (14363104778384944143969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F04LogY ^ 2) = (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) := pow_two q11EdgeS001G028082F04LogY
  have hBridge10 : (q11EdgeS001G028082F04LogY ^ 2) = N3.frac (309505984094028701281) (14363104778384944143969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (309505984094028701281 : Int) * (14363104778384944143969 : Int) = (309505984094028701281 : Int) * 1 * 14363104778384944143969 := rfl
  have hBridge15 : (q11EdgeS001G028082F04LogP0 * (q11EdgeS001G028082F04LogY ^ 2)) = N3.frac (309505984094028701281) (14363104778384944143969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (309505984094028701281 : Int) * 14363104778384944143969 = (309505984094028701281 : Int) * 14363104778384944143969 := rfl
  have hBridge19 : (q11EdgeS001G028082F04LogP0 * (q11EdgeS001G028082F04LogY ^ 2)) = q11EdgeS001G028082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F04LogY ^ 2) 0 q11EdgeS001G028082F04LogP0 q11EdgeS001G028082F04LogP1 q11EdgeS001G028082F04LogP0_exact hBridge19
theorem q11EdgeS001G028082F04LogP2_exact : (q11EdgeS001G028082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G028082F04LogP2 := by
  have hBridge1 : q11EdgeS001G028082F04LogP2 = N3.frac (95793954190013147437277327672591531040961) (206298778874864415431156709561740026199072961) := rfl
  have hBridge2 : q11EdgeS001G028082F04LogP1 = N3.frac (309505984094028701281) (14363104778384944143969) := rfl
  have hBridge3 : q11EdgeS001G028082F04LogY = N3.frac (-17592782159) (119846171313) := rfl
  have hInt4 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17592782159 : Int) * (-17592782159 : Int) * (14363104778384944143969 : Int) = (309505984094028701281 : Int) * 119846171313 * 119846171313 := rfl
  have hBridge8 : (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) = N3.frac (309505984094028701281) (14363104778384944143969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F04LogY ^ 2) = (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) := pow_two q11EdgeS001G028082F04LogY
  have hBridge10 : (q11EdgeS001G028082F04LogY ^ 2) = N3.frac (309505984094028701281) (14363104778384944143969) := hBridge9.trans hBridge8
  have hInt11 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (206298778874864415431156709561740026199072961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309505984094028701281 : Int) * (309505984094028701281 : Int) * (206298778874864415431156709561740026199072961 : Int) = (95793954190013147437277327672591531040961 : Int) * 14363104778384944143969 * 14363104778384944143969 := rfl
  have hBridge15 : (q11EdgeS001G028082F04LogP1 * (q11EdgeS001G028082F04LogY ^ 2)) = N3.frac (95793954190013147437277327672591531040961) (206298778874864415431156709561740026199072961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (206298778874864415431156709561740026199072961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (206298778874864415431156709561740026199072961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95793954190013147437277327672591531040961 : Int) * 206298778874864415431156709561740026199072961 = (95793954190013147437277327672591531040961 : Int) * 206298778874864415431156709561740026199072961 := rfl
  have hBridge19 : (q11EdgeS001G028082F04LogP1 * (q11EdgeS001G028082F04LogY ^ 2)) = q11EdgeS001G028082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F04LogY ^ 2) 1 q11EdgeS001G028082F04LogP1 q11EdgeS001G028082F04LogP2 q11EdgeS001G028082F04LogP1_exact hBridge19
theorem q11EdgeS001G028082F04LogP3_exact : (q11EdgeS001G028082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G028082F04LogP3 := by
  have hBridge1 : q11EdgeS001G028082F04LogP3 = N3.frac (29648802061838323273570142136038232172579242654004960844171041) (2963090976632544056217258568542072669907484796849033431753519122209) := rfl
  have hBridge2 : q11EdgeS001G028082F04LogP2 = N3.frac (95793954190013147437277327672591531040961) (206298778874864415431156709561740026199072961) := rfl
  have hBridge3 : q11EdgeS001G028082F04LogY = N3.frac (-17592782159) (119846171313) := rfl
  have hInt4 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17592782159 : Int) * (-17592782159 : Int) * (14363104778384944143969 : Int) = (309505984094028701281 : Int) * 119846171313 * 119846171313 := rfl
  have hBridge8 : (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) = N3.frac (309505984094028701281) (14363104778384944143969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F04LogY ^ 2) = (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) := pow_two q11EdgeS001G028082F04LogY
  have hBridge10 : (q11EdgeS001G028082F04LogY ^ 2) = N3.frac (309505984094028701281) (14363104778384944143969) := hBridge9.trans hBridge8
  have hInt11 : (206298778874864415431156709561740026199072961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2963090976632544056217258568542072669907484796849033431753519122209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95793954190013147437277327672591531040961 : Int) * (309505984094028701281 : Int) * (2963090976632544056217258568542072669907484796849033431753519122209 : Int) = (29648802061838323273570142136038232172579242654004960844171041 : Int) * 206298778874864415431156709561740026199072961 * 14363104778384944143969 := rfl
  have hBridge15 : (q11EdgeS001G028082F04LogP2 * (q11EdgeS001G028082F04LogY ^ 2)) = N3.frac (29648802061838323273570142136038232172579242654004960844171041) (2963090976632544056217258568542072669907484796849033431753519122209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2963090976632544056217258568542072669907484796849033431753519122209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2963090976632544056217258568542072669907484796849033431753519122209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29648802061838323273570142136038232172579242654004960844171041 : Int) * 2963090976632544056217258568542072669907484796849033431753519122209 = (29648802061838323273570142136038232172579242654004960844171041 : Int) * 2963090976632544056217258568542072669907484796849033431753519122209 := rfl
  have hBridge19 : (q11EdgeS001G028082F04LogP2 * (q11EdgeS001G028082F04LogY ^ 2)) = q11EdgeS001G028082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F04LogY ^ 2) 2 q11EdgeS001G028082F04LogP2 q11EdgeS001G028082F04LogP3 q11EdgeS001G028082F04LogP2_exact hBridge19
theorem q11EdgeS001G028082F04LogP4_exact : (q11EdgeS001G028082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G028082F04LogP4 := by
  have hBridge1 : q11EdgeS001G028082F04LogP4 = N3.frac (9176481659358337446108520623642811847504846513353354193771274810518004404259803521) (42559186165260204403651690005875316071122770179863238469849640465425874615704015801307521) := rfl
  have hBridge2 : q11EdgeS001G028082F04LogP3 = N3.frac (29648802061838323273570142136038232172579242654004960844171041) (2963090976632544056217258568542072669907484796849033431753519122209) := rfl
  have hBridge3 : q11EdgeS001G028082F04LogY = N3.frac (-17592782159) (119846171313) := rfl
  have hInt4 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17592782159 : Int) * (-17592782159 : Int) * (14363104778384944143969 : Int) = (309505984094028701281 : Int) * 119846171313 * 119846171313 := rfl
  have hBridge8 : (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) = N3.frac (309505984094028701281) (14363104778384944143969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F04LogY ^ 2) = (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) := pow_two q11EdgeS001G028082F04LogY
  have hBridge10 : (q11EdgeS001G028082F04LogY ^ 2) = N3.frac (309505984094028701281) (14363104778384944143969) := hBridge9.trans hBridge8
  have hInt11 : (2963090976632544056217258568542072669907484796849033431753519122209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42559186165260204403651690005875316071122770179863238469849640465425874615704015801307521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29648802061838323273570142136038232172579242654004960844171041 : Int) * (309505984094028701281 : Int) * (42559186165260204403651690005875316071122770179863238469849640465425874615704015801307521 : Int) = (9176481659358337446108520623642811847504846513353354193771274810518004404259803521 : Int) * 2963090976632544056217258568542072669907484796849033431753519122209 * 14363104778384944143969 := rfl
  have hBridge15 : (q11EdgeS001G028082F04LogP3 * (q11EdgeS001G028082F04LogY ^ 2)) = N3.frac (9176481659358337446108520623642811847504846513353354193771274810518004404259803521) (42559186165260204403651690005875316071122770179863238469849640465425874615704015801307521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42559186165260204403651690005875316071122770179863238469849640465425874615704015801307521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42559186165260204403651690005875316071122770179863238469849640465425874615704015801307521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9176481659358337446108520623642811847504846513353354193771274810518004404259803521 : Int) * 42559186165260204403651690005875316071122770179863238469849640465425874615704015801307521 = (9176481659358337446108520623642811847504846513353354193771274810518004404259803521 : Int) * 42559186165260204403651690005875316071122770179863238469849640465425874615704015801307521 := rfl
  have hBridge19 : (q11EdgeS001G028082F04LogP3 * (q11EdgeS001G028082F04LogY ^ 2)) = q11EdgeS001G028082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F04LogY ^ 2) 3 q11EdgeS001G028082F04LogP3 q11EdgeS001G028082F04LogP4 q11EdgeS001G028082F04LogP3_exact hBridge19
theorem q11EdgeS001G028082F04LogP5_exact : (q11EdgeS001G028082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G028082F04LogP5 := by
  have hBridge1 : q11EdgeS001G028082F04LogP5 = N3.frac (2840175986500507692620244956261796667018183246136319967447562000249296292853521593414157093191861010401) (611282050174423248969749626521468264280355474320535262940442154404808902762753049234512862729345311262266490849) := rfl
  have hBridge2 : q11EdgeS001G028082F04LogP4 = N3.frac (9176481659358337446108520623642811847504846513353354193771274810518004404259803521) (42559186165260204403651690005875316071122770179863238469849640465425874615704015801307521) := rfl
  have hBridge3 : q11EdgeS001G028082F04LogY = N3.frac (-17592782159) (119846171313) := rfl
  have hInt4 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17592782159 : Int) * (-17592782159 : Int) * (14363104778384944143969 : Int) = (309505984094028701281 : Int) * 119846171313 * 119846171313 := rfl
  have hBridge8 : (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) = N3.frac (309505984094028701281) (14363104778384944143969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F04LogY ^ 2) = (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) := pow_two q11EdgeS001G028082F04LogY
  have hBridge10 : (q11EdgeS001G028082F04LogY ^ 2) = N3.frac (309505984094028701281) (14363104778384944143969) := hBridge9.trans hBridge8
  have hInt11 : (42559186165260204403651690005875316071122770179863238469849640465425874615704015801307521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (611282050174423248969749626521468264280355474320535262940442154404808902762753049234512862729345311262266490849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9176481659358337446108520623642811847504846513353354193771274810518004404259803521 : Int) * (309505984094028701281 : Int) * (611282050174423248969749626521468264280355474320535262940442154404808902762753049234512862729345311262266490849 : Int) = (2840175986500507692620244956261796667018183246136319967447562000249296292853521593414157093191861010401 : Int) * 42559186165260204403651690005875316071122770179863238469849640465425874615704015801307521 * 14363104778384944143969 := rfl
  have hBridge15 : (q11EdgeS001G028082F04LogP4 * (q11EdgeS001G028082F04LogY ^ 2)) = N3.frac (2840175986500507692620244956261796667018183246136319967447562000249296292853521593414157093191861010401) (611282050174423248969749626521468264280355474320535262940442154404808902762753049234512862729345311262266490849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (611282050174423248969749626521468264280355474320535262940442154404808902762753049234512862729345311262266490849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (611282050174423248969749626521468264280355474320535262940442154404808902762753049234512862729345311262266490849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2840175986500507692620244956261796667018183246136319967447562000249296292853521593414157093191861010401 : Int) * 611282050174423248969749626521468264280355474320535262940442154404808902762753049234512862729345311262266490849 = (2840175986500507692620244956261796667018183246136319967447562000249296292853521593414157093191861010401 : Int) * 611282050174423248969749626521468264280355474320535262940442154404808902762753049234512862729345311262266490849 := rfl
  have hBridge19 : (q11EdgeS001G028082F04LogP4 * (q11EdgeS001G028082F04LogY ^ 2)) = q11EdgeS001G028082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F04LogY ^ 2) 4 q11EdgeS001G028082F04LogP4 q11EdgeS001G028082F04LogP5 q11EdgeS001G028082F04LogP4_exact hBridge19
theorem q11EdgeS001G028082F04LogP6_exact : (q11EdgeS001G028082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G028082F04LogP6 := by
  have hBridge1 : q11EdgeS001G028082F04LogP6 = N3.frac (879051463702068409324124179893075920198770540723150087109976572911929145780349297286081087654949557047540517351466463023681) (8779908135801203746199703102867168377418104504946138036542692446074811332406357007665339072805641825677024481602222205692621877039681) := rfl
  have hBridge2 : q11EdgeS001G028082F04LogP5 = N3.frac (2840175986500507692620244956261796667018183246136319967447562000249296292853521593414157093191861010401) (611282050174423248969749626521468264280355474320535262940442154404808902762753049234512862729345311262266490849) := rfl
  have hBridge3 : q11EdgeS001G028082F04LogY = N3.frac (-17592782159) (119846171313) := rfl
  have hInt4 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17592782159 : Int) * (-17592782159 : Int) * (14363104778384944143969 : Int) = (309505984094028701281 : Int) * 119846171313 * 119846171313 := rfl
  have hBridge8 : (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) = N3.frac (309505984094028701281) (14363104778384944143969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F04LogY ^ 2) = (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) := pow_two q11EdgeS001G028082F04LogY
  have hBridge10 : (q11EdgeS001G028082F04LogY ^ 2) = N3.frac (309505984094028701281) (14363104778384944143969) := hBridge9.trans hBridge8
  have hInt11 : (611282050174423248969749626521468264280355474320535262940442154404808902762753049234512862729345311262266490849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8779908135801203746199703102867168377418104504946138036542692446074811332406357007665339072805641825677024481602222205692621877039681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2840175986500507692620244956261796667018183246136319967447562000249296292853521593414157093191861010401 : Int) * (309505984094028701281 : Int) * (8779908135801203746199703102867168377418104504946138036542692446074811332406357007665339072805641825677024481602222205692621877039681 : Int) = (879051463702068409324124179893075920198770540723150087109976572911929145780349297286081087654949557047540517351466463023681 : Int) * 611282050174423248969749626521468264280355474320535262940442154404808902762753049234512862729345311262266490849 * 14363104778384944143969 := rfl
  have hBridge15 : (q11EdgeS001G028082F04LogP5 * (q11EdgeS001G028082F04LogY ^ 2)) = N3.frac (879051463702068409324124179893075920198770540723150087109976572911929145780349297286081087654949557047540517351466463023681) (8779908135801203746199703102867168377418104504946138036542692446074811332406357007665339072805641825677024481602222205692621877039681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8779908135801203746199703102867168377418104504946138036542692446074811332406357007665339072805641825677024481602222205692621877039681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8779908135801203746199703102867168377418104504946138036542692446074811332406357007665339072805641825677024481602222205692621877039681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (879051463702068409324124179893075920198770540723150087109976572911929145780349297286081087654949557047540517351466463023681 : Int) * 8779908135801203746199703102867168377418104504946138036542692446074811332406357007665339072805641825677024481602222205692621877039681 = (879051463702068409324124179893075920198770540723150087109976572911929145780349297286081087654949557047540517351466463023681 : Int) * 8779908135801203746199703102867168377418104504946138036542692446074811332406357007665339072805641825677024481602222205692621877039681 := rfl
  have hBridge19 : (q11EdgeS001G028082F04LogP5 * (q11EdgeS001G028082F04LogY ^ 2)) = q11EdgeS001G028082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F04LogY ^ 2) 5 q11EdgeS001G028082F04LogP5 q11EdgeS001G028082F04LogP6 q11EdgeS001G028082F04LogP5_exact hBridge19
def q11EdgeS001G028082F04LogPositive : QI := ⟨((530948279875 : Rat) / 137438953472), ((1061896559767 : Rat) / 274877906944)⟩
theorem q11EdgeS001G028082F04LogPositive_exact : logPos q11EdgeS001G028082F04LogArgument q11EdgeS001G028082F04LogK = q11EdgeS001G028082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G028082F04LogArgument q11EdgeS001G028082F04LogK q11EdgeS001G028082F04LogDown q11EdgeS001G028082F04LogUp q11EdgeS001G028082F04LogY q11EdgeS001G028082F04LogH0 q11EdgeS001G028082F04LogP6 q11EdgeS001G028082F04LogPositive
    q11EdgeS001G028082F04LogDown_exact q11EdgeS001G028082F04LogUp_exact q11EdgeS001G028082F04LogY_exact q11EdgeS001G028082F04LogH0_exact q11EdgeS001G028082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F04LogDown = N3.frac (51126694577) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G028082F04LogUp = N3.frac (818027113233) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G028082F04LogY = N3.frac (-17592782159) (119846171313) := rfl
  have hBridge7 : q11EdgeS001G028082F04LogH0 = N3.frac (237056235712622596825170994233342563491123722051803246099231933951148676615482666489974535166584972999383191220108) (235343589317152950853353606210765281747936857613406076232070229445851427563659923955287452150797944835972598976865) := rfl
  have hBridge8 : q11EdgeS001G028082F04LogP6 = N3.frac (879051463702068409324124179893075920198770540723150087109976572911929145780349297286081087654949557047540517351466463023681) (8779908135801203746199703102867168377418104504946138036542692446074811332406357007665339072805641825677024481602222205692621877039681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (51126694577 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51126694576 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G028082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (119846171313 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119846171312 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-17592782159 : Int) * 1 < (0 : Int) * 119846171313 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17592782158 rfl
  have hBridge16 : q11EdgeS001G028082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G028082F04LogY) = N3.frac (17592782159) (119846171313) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-17592782159) (119846171313))
  have hInt18 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (235343589317152950853353606210765281747936857613406076232070229445851427563659923955287452150797944835972598976865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28205028122719829237394485830501716741195952721843152937543826262814727244939997459617932542623820806460295781955211313673745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-17592782159 : Int) * (237056235712622596825170994233342563491123722051803246099231933951148676615482666489974535166584972999383191220108 : Int) * (28205028122719829237394485830501716741195952721843152937543826262814727244939997459617932542623820806460295781955211313673745 : Int) = (-4170478714324725472526118309472640933921966172174639021752853911218834815517323958198571154643014205941045324501601464453172 : Int) * 119846171313 * 235343589317152950853353606210765281747936857613406076232070229445851427563659923955287452150797944835972598976865 := rfl
  have hBridge22 : (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogH0) = N3.frac (-4170478714324725472526118309472640933921966172174639021752853911218834815517323958198571154643014205941045324501601464453172) (28205028122719829237394485830501716741195952721843152937543826262814727244939997459617932542623820806460295781955211313673745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28205028122719829237394485830501716741195952721843152937543826262814727244939997459617932542623820806460295781955211313673745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28205028122719829237394485830501716741195952721843152937543826262814727244939997459617932542623820806460295781955211313673745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4170478714324725472526118309472640933921966172174639021752853911218834815517323958198571154643014205941045324501601464453172 : Int) * (28205028122719829237394485830501716741195952721843152937543826262814727244939997459617932542623820806460295781955211313673745 : Int) = (-8340957428649450945052236618945281867843932344349278043505707822437669631034647916397142309286028411882090649003202928906344 : Int) * 1 * 28205028122719829237394485830501716741195952721843152937543826262814727244939997459617932542623820806460295781955211313673745 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogH0)) = N3.frac (-8340957428649450945052236618945281867843932344349278043505707822437669631034647916397142309286028411882090649003202928906344) (28205028122719829237394485830501716741195952721843152937543826262814727244939997459617932542623820806460295781955211313673745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8779908135801203746199703102867168377418104504946138036542692446074811332406357007665339072805641825677024481602222205692621877039681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1052238374555633532678666990775956322843266393127511914965240973130552853357726050470898280691697529793006758230194939184930685295829230424871153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17592782159 : Int) * (879051463702068409324124179893075920198770540723150087109976572911929145780349297286081087654949557047540517351466463023681 : Int) * (1052238374555633532678666990775956322843266393127511914965240973130552853357726050470898280691697529793006758230194939184930685295829230424871153 : Int) = (15464960907460585202954961120323412576505438102569017810787691722832949754156639250082754477923311715270923528490509123169848291307279 : Int) * 119846171313 * 8779908135801203746199703102867168377418104504946138036542692446074811332406357007665339072805641825677024481602222205692621877039681 := rfl
  have hBridge32 : ((-q11EdgeS001G028082F04LogY) * q11EdgeS001G028082F04LogP6) = N3.frac (15464960907460585202954961120323412576505438102569017810787691722832949754156639250082754477923311715270923528490509123169848291307279) (1052238374555633532678666990775956322843266393127511914965240973130552853357726050470898280691697529793006758230194939184930685295829230424871153) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (119846171313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-17592782159 : Int) * (-17592782159 : Int) * (14363104778384944143969 : Int) = (309505984094028701281 : Int) * 119846171313 * 119846171313 := rfl
  have hBridge37 : (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) = N3.frac (309505984094028701281) (14363104778384944143969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G028082F04LogY ^ 2) = (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogY) := pow_two q11EdgeS001G028082F04LogY
  have hBridge39 : (q11EdgeS001G028082F04LogY ^ 2) = N3.frac (309505984094028701281) (14363104778384944143969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 14363104778384944143969 - (309505984094028701281 : Int) * 1) * (14363104778384944143969 : Int) = (14053598794290915442688 : Int) * 1 * 14363104778384944143969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G028082F04LogY ^ 2)) = N3.frac (14053598794290915442688) (14363104778384944143969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1052238374555633532678666990775956322843266393127511914965240973130552853357726050470898280691697529793006758230194939184930685295829230424871153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14363104778384944143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1029564023943887673799692505150601031423562601424116760760655567411339812175521553013603466105854098520320131088660848824840046397323411829293056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14053598794290915442688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (15464960907460585202954961120323412576505438102569017810787691722832949754156639250082754477923311715270923528490509123169848291307279 : Int) * 14363104778384944143969 * (1029564023943887673799692505150601031423562601424116760760655567411339812175521553013603466105854098520320131088660848824840046397323411829293056 : Int) = (15464960907460585202954961120323412576505438102569017810787691722832949754156639250082754477923311715270923528490509123169848291307279 : Int) * 1052238374555633532678666990775956322843266393127511914965240973130552853357726050470898280691697529793006758230194939184930685295829230424871153 * (14053598794290915442688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G028082F04LogY) * q11EdgeS001G028082F04LogP6) / ((1 : Rat) - (q11EdgeS001G028082F04LogY ^ 2))) = N3.frac (15464960907460585202954961120323412576505438102569017810787691722832949754156639250082754477923311715270923528490509123169848291307279) (1029564023943887673799692505150601031423562601424116760760655567411339812175521553013603466105854098520320131088660848824840046397323411829293056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1029564023943887673799692505150601031423562601424116760760655567411339812175521553013603466105854098520320131088660848824840046397323411829293056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (514782011971943836899846252575300515711781300712058380380327783705669906087760776506801733052927049260160065544330424412420023198661705914646528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (15464960907460585202954961120323412576505438102569017810787691722832949754156639250082754477923311715270923528490509123169848291307279 : Int) * (514782011971943836899846252575300515711781300712058380380327783705669906087760776506801733052927049260160065544330424412420023198661705914646528 : Int) = (15464960907460585202954961120323412576505438102569017810787691722832949754156639250082754477923311715270923528490509123169848291307279 : Int) * 1 * 1029564023943887673799692505150601031423562601424116760760655567411339812175521553013603466105854098520320131088660848824840046397323411829293056 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G028082F04LogY) * q11EdgeS001G028082F04LogP6) / ((1 : Rat) - (q11EdgeS001G028082F04LogY ^ 2)))) = N3.frac (15464960907460585202954961120323412576505438102569017810787691722832949754156639250082754477923311715270923528490509123169848291307279) (514782011971943836899846252575300515711781300712058380380327783705669906087760776506801733052927049260160065544330424412420023198661705914646528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G028082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G028082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G028082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G028082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((818027113233 : Int) * 68719476736 - (51126694577 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS001G028082F04LogUp - q11EdgeS001G028082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818027113232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (51126694577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (818027113232 : Int) = (1 : Int) * 1099511627776 * (51126694577 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G028082F04LogUp - q11EdgeS001G028082F04LogDown) / q11EdgeS001G028082F04LogDown) = N3.frac (1) (818027113232) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (28205028122719829237394485830501716741195952721843152937543826262814727244939997459617932542623820806460295781955211313673745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (514782011971943836899846252575300515711781300712058380380327783705669906087760776506801733052927049260160065544330424412420023198661705914646528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (28313010658456911029491543891641528364147971539163210920918028103811844834826842707874095317910987709308803604938173342683101275926393825305559040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8340957428649450945052236618945281867843932344349278043505707822437669631034647916397142309286028411882090649003202928906344 : Int) * 514782011971943836899846252575300515711781300712058380380327783705669906087760776506801733052927049260160065544330424412420023198661705914646528 - (15464960907460585202954961120323412576505438102569017810787691722832949754156639250082754477923311715270923528490509123169848291307279 : Int) * 28205028122719829237394485830501716741195952721843152937543826262814727244939997459617932542623820806460295781955211313673745) * (28313010658456911029491543891641528364147971539163210920918028103811844834826842707874095317910987709308803604938173342683101275926393825305559040 : Int) = (-8372890662457699862263588615495384446561112407207610789715123612653756014862825957199545887675508307657208143174623221511919129155900460054158393 : Int) * 28205028122719829237394485830501716741195952721843152937543826262814727244939997459617932542623820806460295781955211313673745 * 514782011971943836899846252575300515711781300712058380380327783705669906087760776506801733052927049260160065544330424412420023198661705914646528 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082F04LogY) * q11EdgeS001G028082F04LogP6) / ((1 : Rat) - (q11EdgeS001G028082F04LogY ^ 2))))) = N3.frac (-8372890662457699862263588615495384446561112407207610789715123612653756014862825957199545887675508307657208143174623221511919129155900460054158393) (28313010658456911029491543891641528364147971539163210920918028103811844834826842707874095317910987709308803604938173342683101275926393825305559040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G028082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (28313010658456911029491543891641528364147971539163210920918028103811844834826842707874095317910987709308803604938173342683101275926393825305559040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2700139108510676482152132405437615238585278657833405582515528498059448703272518416201982051650141497546081886762444814937887313454284079104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8372890662457699862263588615495384446561112407207610789715123612653756014862825957199545887675508307657208143174623221511919129155900460054158393 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 28313010658456911029491543891641528364147971539163210920918028103811844834826842707874095317910987709308803604938173342683101275926393825305559040) * (2700139108510676482152132405437615238585278657833405582515528498059448703272518416201982051650141497546081886762444814937887313454284079104000000000000000000000 : Int) = (10431061783216555729810048866610910094449565559654000387781143643332851558492515223457304962764570435817227137962700162324430044017945484827053015838943501218583 : Int) * 28313010658456911029491543891641528364147971539163210920918028103811844834826842707874095317910987709308803604938173342683101275926393825305559040 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082F04LogY) * q11EdgeS001G028082F04LogP6) / ((1 : Rat) - (q11EdgeS001G028082F04LogY ^ 2))))) + ((q11EdgeS001G028082F04LogK : Rat) * L2.lo)) = N3.frac (10431061783216555729810048866610910094449565559654000387781143643332851558492515223457304962764570435817227137962700162324430044017945484827053015838943501218583) (2700139108510676482152132405437615238585278657833405582515528498059448703272518416201982051650141497546081886762444814937887313454284079104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (28205028122719829237394485830501716741195952721843152937543826262814727244939997459617932542623820806460295781955211313673745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (514782011971943836899846252575300515711781300712058380380327783705669906087760776506801733052927049260160065544330424412420023198661705914646528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (9437670219485637009830514630547176121382657179721070306972676034603948278275614235958031772636995903102934534979391114227700425308797941768519680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8340957428649450945052236618945281867843932344349278043505707822437669631034647916397142309286028411882090649003202928906344 : Int) * 514782011971943836899846252575300515711781300712058380380327783705669906087760776506801733052927049260160065544330424412420023198661705914646528 + (15464960907460585202954961120323412576505438102569017810787691722832949754156639250082754477923311715270923528490509123169848291307279 : Int) * 28205028122719829237394485830501716741195952721843152937543826262814727244939997459617932542623820806460295781955211313673745) * (9437670219485637009830514630547176121382657179721070306972676034603948278275614235958031772636995903102934534979391114227700425308797941768519680 : Int) = (-2790963553585518054147641414390112907775179007930670866144177217822369975117067161414105190055468438361881284831607211125987708535739049336785901 : Int) * 28205028122719829237394485830501716741195952721843152937543826262814727244939997459617932542623820806460295781955211313673745 * 514782011971943836899846252575300515711781300712058380380327783705669906087760776506801733052927049260160065544330424412420023198661705914646528 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082F04LogY) * q11EdgeS001G028082F04LogP6) / ((1 : Rat) - (q11EdgeS001G028082F04LogY ^ 2))))) = N3.frac (-2790963553585518054147641414390112907775179007930670866144177217822369975117067161414105190055468438361881284831607211125987708535739049336785901) (9437670219485637009830514630547176121382657179721070306972676034603948278275614235958031772636995903102934534979391114227700425308797941768519680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (9437670219485637009830514630547176121382657179721070306972676034603948278275614235958031772636995903102934534979391114227700425308797941768519680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818027113232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (9437670219485637009830514630547176121382657179721070306972676034603948278275614235958031772636995903102934534979391114227700425308797941768519680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2790963553585518054147641414390112907775179007930670866144177217822369975117067161414105190055468438361881284831607211125987708535739049336785901 : Int) * 818027113232 + (1 : Int) * 9437670219485637009830514630547176121382657179721070306972676034603948278275614235958031772636995903102934534979391114227700425308797941768519680) * (9437670219485637009830514630547176121382657179721070306972676034603948278275614235958031772636995903102934534979391114227700425308797941768519680 : Int) = (-2790963553573980942398132658090559199499679934342547788728188786707295968987020003849897811905813000178480957555958514373036815247263055775943661 : Int) * 9437670219485637009830514630547176121382657179721070306972676034603948278275614235958031772636995903102934534979391114227700425308797941768519680 * 818027113232 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082F04LogY) * q11EdgeS001G028082F04LogP6) / ((1 : Rat) - (q11EdgeS001G028082F04LogY ^ 2))))) + ((q11EdgeS001G028082F04LogUp - q11EdgeS001G028082F04LogDown) / q11EdgeS001G028082F04LogDown)) = N3.frac (-2790963553573980942398132658090559199499679934342547788728188786707295968987020003849897811905813000178480957555958514373036815247263055775943661) (9437670219485637009830514630547176121382657179721070306972676034603948278275614235958031772636995903102934534979391114227700425308797941768519680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G028082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9437670219485637009830514630547176121382657179721070306972676034603948278275614235958031772636995903102934534979391114227700425308797941768519680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (900046369503558827384044135145871746195092885944468527505176166019816234424172805400660683883380499182027295587481604979295771151428026368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2790963553573980942398132658090559199499679934342547788728188786707295968987020003849897811905813000178480957555958514373036815247263055775943661 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 9437670219485637009830514630547176121382657179721070306972676034603948278275614235958031772636995903102934534979391114227700425308797941768519680) * (900046369503558827384044135145871746195092885944468527505176166019816234424172805400660683883380499182027295587481604979295771151428026368000000000000000000000 : Int) = (3477020594460696806737648223518640675424400915474171565370415047050499246324086206556714172596144754296743312726910160660542713273536439888081405926352137574819 : Int) * 9437670219485637009830514630547176121382657179721070306972676034603948278275614235958031772636995903102934534979391114227700425308797941768519680 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082F04LogY) * q11EdgeS001G028082F04LogP6) / ((1 : Rat) - (q11EdgeS001G028082F04LogY ^ 2))))) + ((q11EdgeS001G028082F04LogUp - q11EdgeS001G028082F04LogDown) / q11EdgeS001G028082F04LogDown)) + ((q11EdgeS001G028082F04LogK : Rat) * L2.hi)) = N3.frac (3477020594460696806737648223518640675424400915474171565370415047050499246324086206556714172596144754296743312726910160660542713273536439888081405926352137574819) (900046369503558827384044135145871746195092885944468527505176166019816234424172805400660683883380499182027295587481604979295771151428026368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2700139108510676482152132405437615238585278657833405582515528498059448703272518416201982051650141497546081886762444814937887313454284079104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4247586239000 : Int) * 2700139108510676482152132405437615238585278657833405582515528498059448703272518416201982051650141497546081886762444814937887313454284079104000000000000000000000 ≤ (10431061783216555729810048866610910094449565559654000387781143643332851558492515223457304962764570435817227137962700162324430044017945484827053015838943501218583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 783217425339766766682393997500276237635290920642615950126270907140398522388150933187641567215452704773321922481713148513961378484721430126679276940833910161408 rfl
  have hInt115 : (10431061783216555729810048866610910094449565559654000387781143643332851558492515223457304962764570435817227137962700162324430044017945484827053015838943501218583 : Int) * 1099511627776 < ((4247586239000 : Int)+1) * 2700139108510676482152132405437615238585278657833405582515528498059448703272518416201982051650141497546081886762444814937887313454284079104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1916921683170909715469738407937339000949987737190789632389257590919050180884367483014340484434688792772759964280731666423925934969562648977320723059166089838591 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082F04LogY) * q11EdgeS001G028082F04LogP6) / ((1 : Rat) - (q11EdgeS001G028082F04LogY ^ 2))))) + ((q11EdgeS001G028082F04LogK : Rat) * L2.lo))) = N3.frac (4247586239000) 1099511627776 := root129_rdn_cert (4247586239000 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (900046369503558827384044135145871746195092885944468527505176166019816234424172805400660683883380499182027295587481604979295771151428026368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4247586239068 : Int)-1) * 900046369503558827384044135145871746195092885944468527505176166019816234424172805400660683883380499182027295587481604979295771151428026368000000000000000000000 < (3477020594460696806737648223518640675424400915474171565370415047050499246324086206556714172596144754296743312726910160660542713273536439888081405926352137574819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627071351136204374063251462776571543038705767660365375820412227015024522630983639935775712219419607039493326735133059650005898604734173026051958666331678572543 rfl
  have hInt119 : (3477020594460696806737648223518640675424400915474171565370415047050499246324086206556714172596144754296743312726910160660542713273536439888081405926352137574819 : Int) * 1099511627776 ≤ (4247586239068 : Int) * 900046369503558827384044135145871746195092885944468527505176166019816234424172805400660683883380499182027295587481604979295771151428026368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 272975018367354453320792672369300203156387118284103151684763939004791711793189165464884971663960892142533968852348545329289872546693853341948041333668321427456 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082F04LogY) * q11EdgeS001G028082F04LogP6) / ((1 : Rat) - (q11EdgeS001G028082F04LogY ^ 2))))) + ((q11EdgeS001G028082F04LogUp - q11EdgeS001G028082F04LogDown) / q11EdgeS001G028082F04LogDown)) + ((q11EdgeS001G028082F04LogK : Rat) * L2.hi))) = N3.frac (4247586239068) 1099511627776 := root129_rup_cert (4247586239068 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G028082F04LogPositive.lo = N3.frac (530948279875) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G028082F04LogPositive.hi = N3.frac (1061896559767) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4247586239000 : Int) * 137438953472 = (530948279875 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082F04LogY) * q11EdgeS001G028082F04LogP6) / ((1 : Rat) - (q11EdgeS001G028082F04LogY ^ 2))))) + ((q11EdgeS001G028082F04LogK : Rat) * L2.lo))) = q11EdgeS001G028082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4247586239068 : Int) * 274877906944 = (1061896559767 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G028082F04LogY * q11EdgeS001G028082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082F04LogY) * q11EdgeS001G028082F04LogP6) / ((1 : Rat) - (q11EdgeS001G028082F04LogY ^ 2))))) + ((q11EdgeS001G028082F04LogUp - q11EdgeS001G028082F04LogDown) / q11EdgeS001G028082F04LogDown)) + ((q11EdgeS001G028082F04LogK : Rat) * L2.hi))) = q11EdgeS001G028082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G028082F04LogValue : QI := ⟨((530948279875 : Rat) / 137438953472), ((1061896559767 : Rat) / 274877906944)⟩
theorem q11EdgeS001G028082F04LogValue_exact : logI q11EdgeS001G028082F04LogArgument = q11EdgeS001G028082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G028082F04LogArgument q11EdgeS001G028082F04LogK q11EdgeS001G028082F04LogPositive q11EdgeS001G028082F04LogValue q11EdgeS001G028082F04LogK_exact q11EdgeS001G028082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F04LogArgument = N3.frac (1196979053352455585483638994224034787809059561) (25138462063112790426880581496135014025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25138462063112790426880581496135014025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25138462063112790426880581496135014024999999 rfl
  have hInt7 : (0 : Int) * 25138462063112790426880581496135014025000000 < (1196979053352455585483638994224034787809059561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196979053352455585483638994224034787809059560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G028082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082F04LogPositive.lo = N3.frac (530948279875) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G028082F04LogPositive.hi = N3.frac (1061896559767) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G028082F04LogValue.lo = N3.frac (530948279875) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G028082F04LogValue.hi = N3.frac (1061896559767) (274877906944) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (530948279875 : Int) * 137438953472 = (530948279875 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G028082F04LogPositive.lo = q11EdgeS001G028082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1061896559767 : Int) * 274877906944 = (1061896559767 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G028082F04LogPositive.hi = q11EdgeS001G028082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G028082F04AtanMagnitude : Rat := ((34592145065105152881581 : Rat) / 602123863650000000000)
def q11EdgeS001G028082F04AtanReduced : Rat := ((602123863650000000000 : Rat) / 34592145065105152881581)
def q11EdgeS001G028082F04AtanRatio : Rat := ((602123863650000000000 : Rat) / 34592145065105152881581)
def q11EdgeS001G028082F04AtanDown : Rat := ((19138512173 : Rat) / 1099511627776)
def q11EdgeS001G028082F04AtanUp : Rat := ((9569256087 : Rat) / 549755813888)
def q11EdgeS001G028082F04AtanIndex : Nat := 0
theorem q11EdgeS001G028082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G028082F04AtanArgument = q11EdgeS001G028082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G028082F04AtanArgument = N3.frac (34592145065105152881581) (602123863650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt5 : (0 : Int) * 602123863650000000000 ≤ (34592145065105152881581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34592145065105152881581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G028082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G028082F04AtanMagnitude = N3.frac (34592145065105152881581) (602123863650000000000) := rfl
  have hInt8 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34592145065105152881581 : Int) * 602123863650000000000 = (34592145065105152881581 : Int) * 602123863650000000000 := rfl
  have hBridge11 : q11EdgeS001G028082F04AtanArgument = q11EdgeS001G028082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G028082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G028082F04AtanMagnitude = q11EdgeS001G028082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G028082F04AtanMagnitude = N3.frac (34592145065105152881581) (602123863650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt5 : (1 : Int) * 602123863650000000000 < (34592145065105152881581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33990021201455152881580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G028082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34592145065105152881581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34592145065105152881581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 602123863650000000000 * (34592145065105152881581 : Int) = (602123863650000000000 : Int) * 1 * (34592145065105152881581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G028082F04AtanMagnitude) = N3.frac (602123863650000000000) (34592145065105152881581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G028082F04AtanReduced = N3.frac (602123863650000000000) (34592145065105152881581) := rfl
  have hInt14 : (34592145065105152881581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34592145065105152881581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (602123863650000000000 : Int) * 34592145065105152881581 = (602123863650000000000 : Int) * 34592145065105152881581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G028082F04AtanMagnitude) = q11EdgeS001G028082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G028082F04AtanIndex_exact : atIdx q11EdgeS001G028082F04AtanReduced = q11EdgeS001G028082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G028082F04AtanReduced = N3.frac (602123863650000000000) (34592145065105152881581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34592145065105152881581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34592145065105152881580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (602123863650000000000 : Int) * 8 < (1 : Int) * 34592145065105152881581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29775154155905152881580 rfl
  have hBridge13 : q11EdgeS001G028082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G028082F04AtanIndex]
theorem q11EdgeS001G028082F04AtanRatio_exact : (q11EdgeS001G028082F04AtanReduced - (q11EdgeS001G028082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G028082F04AtanReduced * ((q11EdgeS001G028082F04AtanIndex : Rat) / 4)) = q11EdgeS001G028082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G028082F04AtanReduced = N3.frac (602123863650000000000) (34592145065105152881581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G028082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G028082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G028082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G028082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34592145065105152881581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34592145065105152881581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((602123863650000000000 : Int) * 1 - (0 : Int) * 34592145065105152881581) * (34592145065105152881581 : Int) = (602123863650000000000 : Int) * 34592145065105152881581 * 1 := rfl
  have hBridge16 : (q11EdgeS001G028082F04AtanReduced - ((q11EdgeS001G028082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (602123863650000000000) (34592145065105152881581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34592145065105152881581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (602123863650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34592145065105152881581 * 1 := rfl
  have hBridge22 : (q11EdgeS001G028082F04AtanReduced * ((q11EdgeS001G028082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G028082F04AtanReduced * ((q11EdgeS001G028082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34592145065105152881581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34592145065105152881581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (602123863650000000000 : Int) * 1 * (34592145065105152881581 : Int) = (602123863650000000000 : Int) * 34592145065105152881581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082F04AtanReduced - ((q11EdgeS001G028082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082F04AtanReduced * ((q11EdgeS001G028082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (602123863650000000000) (34592145065105152881581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G028082F04AtanRatio = N3.frac (602123863650000000000) (34592145065105152881581) := rfl
  have hInt35 : (34592145065105152881581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34592145065105152881581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (602123863650000000000 : Int) * 34592145065105152881581 = (602123863650000000000 : Int) * 34592145065105152881581 := rfl
  have hBridge38 : ((q11EdgeS001G028082F04AtanReduced - ((q11EdgeS001G028082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082F04AtanReduced * ((q11EdgeS001G028082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G028082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G028082F04AtanDown_exact : rdn q11EdgeS001G028082F04AtanRatio = q11EdgeS001G028082F04AtanDown := by
  have hBridge1 : q11EdgeS001G028082F04AtanRatio = N3.frac (602123863650000000000) (34592145065105152881581) := rfl
  have hInt2 : 0 < (34592145065105152881581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (19138512173 : Int) * 34592145065105152881581 ≤ (602123863650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25888930793236004014487 rfl
  have hInt4 : (602123863650000000000 : Int) * 1099511627776 < ((19138512173 : Int)+1) * 34592145065105152881581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8703214271869148867093 rfl
  have hBridge5 : (rdn q11EdgeS001G028082F04AtanRatio) = N3.frac (19138512173) 1099511627776 := root129_rdn_cert (19138512173 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082F04AtanDown = N3.frac (19138512173) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19138512173 : Int) * 1099511627776 = (19138512173 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G028082F04AtanRatio) = q11EdgeS001G028082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G028082F04AtanUp_exact : rup q11EdgeS001G028082F04AtanRatio = q11EdgeS001G028082F04AtanUp := by
  have hBridge1 : q11EdgeS001G028082F04AtanRatio = N3.frac (602123863650000000000) (34592145065105152881581) := rfl
  have hInt2 : 0 < (34592145065105152881581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((19138512174 : Int)-1) * 34592145065105152881581 < (602123863650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25888930793236004014486 rfl
  have hInt4 : (602123863650000000000 : Int) * 1099511627776 ≤ (19138512174 : Int) * 34592145065105152881581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8703214271869148867094 rfl
  have hBridge5 : (rup q11EdgeS001G028082F04AtanRatio) = N3.frac (19138512174) 1099511627776 := root129_rup_cert (19138512174 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082F04AtanUp = N3.frac (9569256087) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19138512174 : Int) * 549755813888 = (9569256087 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G028082F04AtanRatio) = q11EdgeS001G028082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G028082F04AtanH0 : Rat := ((813326577154266204675409203474821402144551620373443246905277826333264891205741051193506647830714668089917092900540218664423 : Rat) / (315 * 2 ^ 400))
def q11EdgeS001G028082F04AtanH1 : Rat := ((224237876171614138999210575441491721994119000219052766752537863225930322357556134155274433511325873 : Rat) / (315 * 2 ^ 320))
def q11EdgeS001G028082F04AtanH2 : Rat := ((111287281235336176983706827309920187025475751118317735591204500898687550583 : Rat) / (315 * 2 ^ 240))
def q11EdgeS001G028082F04AtanH3 : Rat := ((13150415844511325940625918033611830162596173827309 : Rat) / (63 * 2 ^ 160))
def q11EdgeS001G028082F04AtanH4 : Rat := ((1208626133811559663557325 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G028082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082F04AtanP1 : Rat := ((366282648196069181929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G028082F04AtanP2 : Rat := ((134162978369525382334738860086307300161041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G028082F04AtanP3 : Rat := ((49141571007061704958851536039287342779685186593643958827028089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G028082F04AtanP4 : Rat := ((17999704764981735617783324832643583224814900854871088623942311567608027824534203681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G028082F04AtanP5 : Rat := ((6592979528064915181951084219150186428107679392300331342884083181474526809578207081737518159213130480649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G028082F04AtanP6 : Rat := ((2414894001042087551282777350393263863524301245493707445519915772637674409226195572497548016367500650205328946247983994991921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G028082F04AtanH6_exact : hsum (-q11EdgeS001G028082F04AtanDown ^ 2) 6 0 = q11EdgeS001G028082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G028082F04AtanDown = N3.frac (19138512173) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19138512173 : Int) * (19138512173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366282648196069181929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F04AtanDown ^ 2) = (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) := pow_two q11EdgeS001G028082F04AtanDown
  have hBridge8 : (q11EdgeS001G028082F04AtanDown ^ 2) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F04AtanDown ^ 2)) = N3.frac (-366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G028082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G028082F04AtanH5_exact : hsum (-q11EdgeS001G028082F04AtanDown ^ 2) 5 1 = q11EdgeS001G028082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G028082F04AtanDown = N3.frac (19138512173) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19138512173 : Int) * (19138512173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366282648196069181929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F04AtanDown ^ 2) = (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) := pow_two q11EdgeS001G028082F04AtanDown
  have hBridge8 : (q11EdgeS001G028082F04AtanDown ^ 2) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F04AtanDown ^ 2)) = N3.frac (-366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-366282648196069181929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F04AtanDown ^ 2)) * q11EdgeS001G028082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082F04AtanDown ^ 2)) * q11EdgeS001G028082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082F04AtanDown ^ 2)) * q11EdgeS001G028082F04AtanH6)) = q11EdgeS001G028082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F04AtanDown ^ 2) 5 0 q11EdgeS001G028082F04AtanH6 q11EdgeS001G028082F04AtanH5 q11EdgeS001G028082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_46adc9123273dbde : q11EdgeS001G028082F04AtanH4 = N3.frac (1208626133811559663557325) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G028082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F04AtanH4_exact : hsum (-q11EdgeS001G028082F04AtanDown ^ 2) 4 2 = q11EdgeS001G028082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G028082F04AtanDown = N3.frac (19138512173) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19138512173 : Int) * (19138512173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366282648196069181929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F04AtanDown ^ 2) = (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) := pow_two q11EdgeS001G028082F04AtanDown
  have hBridge8 : (q11EdgeS001G028082F04AtanDown ^ 2) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F04AtanDown ^ 2)) = N3.frac (-366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F04AtanH4 = N3.frac (1208626133811559663557325) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_46adc9123273dbde
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-366282648196069181929 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-33298422563279016539 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F04AtanDown ^ 2)) * q11EdgeS001G028082F04AtanH5) = N3.frac (-33298422563279016539) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-33298422563279016539 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208626133811559663557325 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082F04AtanDown ^ 2)) * q11EdgeS001G028082F04AtanH5)) = N3.frac (1208626133811559663557325) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208626133811559663557325 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208626133811559663557325 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082F04AtanDown ^ 2)) * q11EdgeS001G028082F04AtanH5)) = q11EdgeS001G028082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F04AtanDown ^ 2) 4 1 q11EdgeS001G028082F04AtanH5 q11EdgeS001G028082F04AtanH4 q11EdgeS001G028082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_be8d1bedebcbc6cc : q11EdgeS001G028082F04AtanH3 = N3.frac (13150415844511325940625918033611830162596173827309) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G028082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F04AtanH3_exact : hsum (-q11EdgeS001G028082F04AtanDown ^ 2) 3 3 = q11EdgeS001G028082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G028082F04AtanDown = N3.frac (19138512173) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19138512173 : Int) * (19138512173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366282648196069181929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F04AtanDown ^ 2) = (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) := pow_two q11EdgeS001G028082F04AtanDown
  have hBridge8 : (q11EdgeS001G028082F04AtanDown ^ 2) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F04AtanDown ^ 2)) = N3.frac (-366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F04AtanH3 = N3.frac (13150415844511325940625918033611830162596173827309) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_be8d1bedebcbc6cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F04AtanH4 = N3.frac (1208626133811559663557325) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_46adc9123273dbde
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-366282648196069181929 : Int) * (1208626133811559663557325 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-442698780971474743892208690673859186745579925 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F04AtanDown ^ 2)) * q11EdgeS001G028082F04AtanH4) = N3.frac (-442698780971474743892208690673859186745579925) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-442698780971474743892208690673859186745579925 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13150415844511325940625918033611830162596173827309 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082F04AtanDown ^ 2)) * q11EdgeS001G028082F04AtanH4)) = N3.frac (13150415844511325940625918033611830162596173827309) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13150415844511325940625918033611830162596173827309 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13150415844511325940625918033611830162596173827309 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082F04AtanDown ^ 2)) * q11EdgeS001G028082F04AtanH4)) = q11EdgeS001G028082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F04AtanDown ^ 2) 3 2 q11EdgeS001G028082F04AtanH4 q11EdgeS001G028082F04AtanH3 q11EdgeS001G028082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2cada4436b4a4eef : q11EdgeS001G028082F04AtanH2 = N3.frac (111287281235336176983706827309920187025475751118317735591204500898687550583) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G028082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F04AtanH2_exact : hsum (-q11EdgeS001G028082F04AtanDown ^ 2) 2 4 = q11EdgeS001G028082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G028082F04AtanDown = N3.frac (19138512173) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19138512173 : Int) * (19138512173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366282648196069181929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F04AtanDown ^ 2) = (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) := pow_two q11EdgeS001G028082F04AtanDown
  have hBridge8 : (q11EdgeS001G028082F04AtanDown ^ 2) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F04AtanDown ^ 2)) = N3.frac (-366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F04AtanH2 = N3.frac (111287281235336176983706827309920187025475751118317735591204500898687550583) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2cada4436b4a4eef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F04AtanH3 = N3.frac (13150415844511325940625918033611830162596173827309) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_be8d1bedebcbc6cc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-366282648196069181929 : Int) * (13150415844511325940625918033611830162596173827309 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-4816769140407156008183047376735894331146876969251754091337956549499061 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F04AtanDown ^ 2)) * q11EdgeS001G028082F04AtanH3) = N3.frac (-4816769140407156008183047376735894331146876969251754091337956549499061) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-4816769140407156008183047376735894331146876969251754091337956549499061 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111287281235336176983706827309920187025475751118317735591204500898687550583 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082F04AtanDown ^ 2)) * q11EdgeS001G028082F04AtanH3)) = N3.frac (111287281235336176983706827309920187025475751118317735591204500898687550583) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111287281235336176983706827309920187025475751118317735591204500898687550583 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111287281235336176983706827309920187025475751118317735591204500898687550583 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082F04AtanDown ^ 2)) * q11EdgeS001G028082F04AtanH3)) = q11EdgeS001G028082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F04AtanDown ^ 2) 2 3 q11EdgeS001G028082F04AtanH3 q11EdgeS001G028082F04AtanH2 q11EdgeS001G028082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_42de5bddf2bb892b : q11EdgeS001G028082F04AtanH1 = N3.frac (224237876171614138999210575441491721994119000219052766752537863225930322357556134155274433511325873) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G028082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F04AtanH1_exact : hsum (-q11EdgeS001G028082F04AtanDown ^ 2) 1 5 = q11EdgeS001G028082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G028082F04AtanDown = N3.frac (19138512173) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19138512173 : Int) * (19138512173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366282648196069181929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F04AtanDown ^ 2) = (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) := pow_two q11EdgeS001G028082F04AtanDown
  have hBridge8 : (q11EdgeS001G028082F04AtanDown ^ 2) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F04AtanDown ^ 2)) = N3.frac (-366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F04AtanH1 = N3.frac (224237876171614138999210575441491721994119000219052766752537863225930322357556134155274433511325873) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_42de5bddf2bb892b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F04AtanH2 = N3.frac (111287281235336176983706827309920187025475751118317735591204500898687550583) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2cada4436b4a4eef
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-366282648196069181929 : Int) * (111287281235336176983706827309920187025475751118317735591204500898687550583 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-40762600081419652266703706311250039164974628395774091901505595402748849411123597136585617014607 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F04AtanDown ^ 2)) * q11EdgeS001G028082F04AtanH2) = N3.frac (-40762600081419652266703706311250039164974628395774091901505595402748849411123597136585617014607) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-40762600081419652266703706311250039164974628395774091901505595402748849411123597136585617014607 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224237876171614138999210575441491721994119000219052766752537863225930322357556134155274433511325873 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082F04AtanDown ^ 2)) * q11EdgeS001G028082F04AtanH2)) = N3.frac (224237876171614138999210575441491721994119000219052766752537863225930322357556134155274433511325873) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224237876171614138999210575441491721994119000219052766752537863225930322357556134155274433511325873 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224237876171614138999210575441491721994119000219052766752537863225930322357556134155274433511325873 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082F04AtanDown ^ 2)) * q11EdgeS001G028082F04AtanH2)) = q11EdgeS001G028082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F04AtanDown ^ 2) 1 4 q11EdgeS001G028082F04AtanH2 q11EdgeS001G028082F04AtanH1 q11EdgeS001G028082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a5caa85683c98ccf : q11EdgeS001G028082F04AtanH0 = N3.frac (813326577154266204675409203474821402144551620373443246905277826333264891205741051193506647830714668089917092900540218664423) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G028082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F04AtanH0_exact : hsum (-q11EdgeS001G028082F04AtanDown ^ 2) 0 6 = q11EdgeS001G028082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G028082F04AtanDown = N3.frac (19138512173) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19138512173 : Int) * (19138512173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366282648196069181929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F04AtanDown ^ 2) = (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) := pow_two q11EdgeS001G028082F04AtanDown
  have hBridge8 : (q11EdgeS001G028082F04AtanDown ^ 2) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F04AtanDown ^ 2)) = N3.frac (-366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F04AtanH0 = N3.frac (813326577154266204675409203474821402144551620373443246905277826333264891205741051193506647830714668089917092900540218664423) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a5caa85683c98ccf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F04AtanH1 = N3.frac (224237876171614138999210575441491721994119000219052766752537863225930322357556134155274433511325873) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_42de5bddf2bb892b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-366282648196069181929 : Int) * (224237876171614138999210575441491721994119000219052766752537863225930322357556134155274433511325873 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-82134443110001066205335706127338269305704367762159636379870977039109729563925114831638452528748812392406270875241749017 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F04AtanDown ^ 2)) * q11EdgeS001G028082F04AtanH1) = N3.frac (-82134443110001066205335706127338269305704367762159636379870977039109729563925114831638452528748812392406270875241749017) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-82134443110001066205335706127338269305704367762159636379870977039109729563925114831638452528748812392406270875241749017 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813326577154266204675409203474821402144551620373443246905277826333264891205741051193506647830714668089917092900540218664423 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082F04AtanDown ^ 2)) * q11EdgeS001G028082F04AtanH1)) = N3.frac (813326577154266204675409203474821402144551620373443246905277826333264891205741051193506647830714668089917092900540218664423) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813326577154266204675409203474821402144551620373443246905277826333264891205741051193506647830714668089917092900540218664423 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813326577154266204675409203474821402144551620373443246905277826333264891205741051193506647830714668089917092900540218664423 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082F04AtanDown ^ 2)) * q11EdgeS001G028082F04AtanH1)) = q11EdgeS001G028082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F04AtanDown ^ 2) 0 5 q11EdgeS001G028082F04AtanH1 q11EdgeS001G028082F04AtanH0 q11EdgeS001G028082F04AtanH1_exact hBridge33
theorem q11EdgeS001G028082F04AtanP0_exact : (q11EdgeS001G028082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G028082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G028082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7a43528f6a97da94 : q11EdgeS001G028082F04AtanP1 = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G028082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F04AtanP1_exact : (q11EdgeS001G028082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G028082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G028082F04AtanP1 = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7a43528f6a97da94
  have hBridge2 : q11EdgeS001G028082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082F04AtanDown = N3.frac (19138512173) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19138512173 : Int) * (19138512173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366282648196069181929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F04AtanDown ^ 2) = (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) := pow_two q11EdgeS001G028082F04AtanDown
  have hBridge10 : (q11EdgeS001G028082F04AtanDown ^ 2) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (366282648196069181929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366282648196069181929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F04AtanP0 * (q11EdgeS001G028082F04AtanDown ^ 2)) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (366282648196069181929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (366282648196069181929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F04AtanP0 * (q11EdgeS001G028082F04AtanDown ^ 2)) = q11EdgeS001G028082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F04AtanDown ^ 2) 0 q11EdgeS001G028082F04AtanP0 q11EdgeS001G028082F04AtanP1 q11EdgeS001G028082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_92831d03f1510a72 : q11EdgeS001G028082F04AtanP2 = N3.frac (134162978369525382334738860086307300161041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G028082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F04AtanP2_exact : (q11EdgeS001G028082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G028082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G028082F04AtanP2 = N3.frac (134162978369525382334738860086307300161041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_92831d03f1510a72
  have hBridge2 : q11EdgeS001G028082F04AtanP1 = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7a43528f6a97da94
  have hBridge3 : q11EdgeS001G028082F04AtanDown = N3.frac (19138512173) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19138512173 : Int) * (19138512173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366282648196069181929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F04AtanDown ^ 2) = (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) := pow_two q11EdgeS001G028082F04AtanDown
  have hBridge10 : (q11EdgeS001G028082F04AtanDown ^ 2) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (366282648196069181929 : Int) * (366282648196069181929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (134162978369525382334738860086307300161041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F04AtanP1 * (q11EdgeS001G028082F04AtanDown ^ 2)) = N3.frac (134162978369525382334738860086307300161041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (134162978369525382334738860086307300161041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (134162978369525382334738860086307300161041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F04AtanP1 * (q11EdgeS001G028082F04AtanDown ^ 2)) = q11EdgeS001G028082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F04AtanDown ^ 2) 1 q11EdgeS001G028082F04AtanP1 q11EdgeS001G028082F04AtanP2 q11EdgeS001G028082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_516ea76c0fe29a99 : q11EdgeS001G028082F04AtanP3 = N3.frac (49141571007061704958851536039287342779685186593643958827028089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G028082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F04AtanP3_exact : (q11EdgeS001G028082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G028082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G028082F04AtanP3 = N3.frac (49141571007061704958851536039287342779685186593643958827028089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_516ea76c0fe29a99
  have hBridge2 : q11EdgeS001G028082F04AtanP2 = N3.frac (134162978369525382334738860086307300161041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_92831d03f1510a72
  have hBridge3 : q11EdgeS001G028082F04AtanDown = N3.frac (19138512173) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19138512173 : Int) * (19138512173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366282648196069181929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F04AtanDown ^ 2) = (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) := pow_two q11EdgeS001G028082F04AtanDown
  have hBridge10 : (q11EdgeS001G028082F04AtanDown ^ 2) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (134162978369525382334738860086307300161041 : Int) * (366282648196069181929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (49141571007061704958851536039287342779685186593643958827028089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F04AtanP2 * (q11EdgeS001G028082F04AtanDown ^ 2)) = N3.frac (49141571007061704958851536039287342779685186593643958827028089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49141571007061704958851536039287342779685186593643958827028089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (49141571007061704958851536039287342779685186593643958827028089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F04AtanP2 * (q11EdgeS001G028082F04AtanDown ^ 2)) = q11EdgeS001G028082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F04AtanDown ^ 2) 2 q11EdgeS001G028082F04AtanP2 q11EdgeS001G028082F04AtanP3 q11EdgeS001G028082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_72ae6be20d2fbcd9 : q11EdgeS001G028082F04AtanP4 = N3.frac (17999704764981735617783324832643583224814900854871088623942311567608027824534203681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G028082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F04AtanP4_exact : (q11EdgeS001G028082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G028082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G028082F04AtanP4 = N3.frac (17999704764981735617783324832643583224814900854871088623942311567608027824534203681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_72ae6be20d2fbcd9
  have hBridge2 : q11EdgeS001G028082F04AtanP3 = N3.frac (49141571007061704958851536039287342779685186593643958827028089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_516ea76c0fe29a99
  have hBridge3 : q11EdgeS001G028082F04AtanDown = N3.frac (19138512173) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19138512173 : Int) * (19138512173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366282648196069181929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F04AtanDown ^ 2) = (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) := pow_two q11EdgeS001G028082F04AtanDown
  have hBridge10 : (q11EdgeS001G028082F04AtanDown ^ 2) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49141571007061704958851536039287342779685186593643958827028089 : Int) * (366282648196069181929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (17999704764981735617783324832643583224814900854871088623942311567608027824534203681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F04AtanP3 * (q11EdgeS001G028082F04AtanDown ^ 2)) = N3.frac (17999704764981735617783324832643583224814900854871088623942311567608027824534203681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17999704764981735617783324832643583224814900854871088623942311567608027824534203681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (17999704764981735617783324832643583224814900854871088623942311567608027824534203681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F04AtanP3 * (q11EdgeS001G028082F04AtanDown ^ 2)) = q11EdgeS001G028082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F04AtanDown ^ 2) 3 q11EdgeS001G028082F04AtanP3 q11EdgeS001G028082F04AtanP4 q11EdgeS001G028082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_90dca3e740111775 : q11EdgeS001G028082F04AtanP5 = N3.frac (6592979528064915181951084219150186428107679392300331342884083181474526809578207081737518159213130480649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G028082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F04AtanP5_exact : (q11EdgeS001G028082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G028082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G028082F04AtanP5 = N3.frac (6592979528064915181951084219150186428107679392300331342884083181474526809578207081737518159213130480649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_90dca3e740111775
  have hBridge2 : q11EdgeS001G028082F04AtanP4 = N3.frac (17999704764981735617783324832643583224814900854871088623942311567608027824534203681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_72ae6be20d2fbcd9
  have hBridge3 : q11EdgeS001G028082F04AtanDown = N3.frac (19138512173) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19138512173 : Int) * (19138512173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366282648196069181929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F04AtanDown ^ 2) = (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) := pow_two q11EdgeS001G028082F04AtanDown
  have hBridge10 : (q11EdgeS001G028082F04AtanDown ^ 2) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17999704764981735617783324832643583224814900854871088623942311567608027824534203681 : Int) * (366282648196069181929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6592979528064915181951084219150186428107679392300331342884083181474526809578207081737518159213130480649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F04AtanP4 * (q11EdgeS001G028082F04AtanDown ^ 2)) = N3.frac (6592979528064915181951084219150186428107679392300331342884083181474526809578207081737518159213130480649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6592979528064915181951084219150186428107679392300331342884083181474526809578207081737518159213130480649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6592979528064915181951084219150186428107679392300331342884083181474526809578207081737518159213130480649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F04AtanP4 * (q11EdgeS001G028082F04AtanDown ^ 2)) = q11EdgeS001G028082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F04AtanDown ^ 2) 4 q11EdgeS001G028082F04AtanP4 q11EdgeS001G028082F04AtanP5 q11EdgeS001G028082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ea6b6609f5897e62 : q11EdgeS001G028082F04AtanP6 = N3.frac (2414894001042087551282777350393263863524301245493707445519915772637674409226195572497548016367500650205328946247983994991921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G028082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F04AtanP6_exact : (q11EdgeS001G028082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G028082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G028082F04AtanP6 = N3.frac (2414894001042087551282777350393263863524301245493707445519915772637674409226195572497548016367500650205328946247983994991921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ea6b6609f5897e62
  have hBridge2 : q11EdgeS001G028082F04AtanP5 = N3.frac (6592979528064915181951084219150186428107679392300331342884083181474526809578207081737518159213130480649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_90dca3e740111775
  have hBridge3 : q11EdgeS001G028082F04AtanDown = N3.frac (19138512173) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19138512173 : Int) * (19138512173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (366282648196069181929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F04AtanDown ^ 2) = (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanDown) := pow_two q11EdgeS001G028082F04AtanDown
  have hBridge10 : (q11EdgeS001G028082F04AtanDown ^ 2) = N3.frac (366282648196069181929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6592979528064915181951084219150186428107679392300331342884083181474526809578207081737518159213130480649 : Int) * (366282648196069181929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2414894001042087551282777350393263863524301245493707445519915772637674409226195572497548016367500650205328946247983994991921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F04AtanP5 * (q11EdgeS001G028082F04AtanDown ^ 2)) = N3.frac (2414894001042087551282777350393263863524301245493707445519915772637674409226195572497548016367500650205328946247983994991921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2414894001042087551282777350393263863524301245493707445519915772637674409226195572497548016367500650205328946247983994991921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2414894001042087551282777350393263863524301245493707445519915772637674409226195572497548016367500650205328946247983994991921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F04AtanP5 * (q11EdgeS001G028082F04AtanDown ^ 2)) = q11EdgeS001G028082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F04AtanDown ^ 2) 5 q11EdgeS001G028082F04AtanP5 q11EdgeS001G028082F04AtanP6 q11EdgeS001G028082F04AtanP5_exact hBridge19
def q11EdgeS001G028082F04AtanSeries : QI := ⟨((244633620150780752093405033903567077309056144159697204003080161923129968766802042194198878592031347188060879465216778125362274548825917564067826743658953704657 : Rat) / (4095 * 2 ^ 520)), ((244633620163564312406978139102363050625449061215271736002370453121441182756712759159332812130583613940414954593952327299398824934464735896224375364178159205167 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS001G028082F04AtanShifted : QI := ⟨((244633620150780752093405033903567077309056144159697204003080161923129968766802042194198878592031347188060879465216778125362274548825917564067826743658953704657 : Rat) / (4095 * 2 ^ 520)), ((244633620163564312406978139102363050625449061215271736002370453121441182756712759159332812130583613940414954593952327299398824934464735896224375364178159205167 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS001G028082F04AtanPositive : QI := ⟨((416449856326055930487817583932356204929095926717666017580225367850207951355569903373899555152055828859815375405123922977360149771985016427261221311840615160586879785590687437 : Rat) / (78105926513671875 * 2 ^ 520)), ((416449856326299757552023735346166612382127850516917007399963491459436625349988744480858820515340622152546827955058447326203087649134771974142164323556815123995182600353380659 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS001G028082F04AtanValue : QI := ⟨((1707972246527 : Rat) / 1099511627776), ((1707972246529 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_28f0e961524d94c3 : q11EdgeS001G028082F04AtanSeries.lo = N3.frac (244633620150780752093405033903567077309056144159697204003080161923129968766802042194198878592031347188060879465216778125362274548825917564067826743658953704657) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff0180d5fd2ab8ec : q11EdgeS001G028082F04AtanSeries.hi = N3.frac (244633620163564312406978139102363050625449061215271736002370453121441182756712759159332812130583613940414954593952327299398824934464735896224375364178159205167) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F04AtanSeries_exact : atser q11EdgeS001G028082F04AtanRatio = q11EdgeS001G028082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G028082F04AtanRatio q11EdgeS001G028082F04AtanDown q11EdgeS001G028082F04AtanUp q11EdgeS001G028082F04AtanH0 q11EdgeS001G028082F04AtanP6 q11EdgeS001G028082F04AtanSeries
    q11EdgeS001G028082F04AtanDown_exact q11EdgeS001G028082F04AtanUp_exact q11EdgeS001G028082F04AtanH0_exact q11EdgeS001G028082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F04AtanDown = N3.frac (19138512173) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G028082F04AtanUp = N3.frac (9569256087) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G028082F04AtanH0 = N3.frac (813326577154266204675409203474821402144551620373443246905277826333264891205741051193506647830714668089917092900540218664423) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a5caa85683c98ccf
  have hBridge7 : q11EdgeS001G028082F04AtanP6 = N3.frac (2414894001042087551282777350393263863524301245493707445519915772637674409226195572497548016367500650205328946247983994991921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ea6b6609f5897e62
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (19138512173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19138512173 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G028082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (19138512173 : Int) * (813326577154266204675409203474821402144551620373443246905277826333264891205741051193506647830714668089917092900540218664423 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (15565860597491347457062828554459103303944429492144018386821304257226170075174595755752743158064556718528532941037760853185141387521179 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanH0) = N3.frac (15565860597491347457062828554459103303944429492144018386821304257226170075174595755752743158064556718528532941037760853185141387521179) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19138512173 : Int) * (2414894001042087551282777350393263863524301245493707445519915772637674409226195572497548016367500650205328946247983994991921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (46217478235448667285557196085750166789260850068200381340983642328560831999386127474723026723901414435540102987236304364862051095154333 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanP6) = N3.frac (46217478235448667285557196085750166789260850068200381340983642328560831999386127474723026723901414435540102987236304364862051095154333) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (46217478235448667285557196085750166789260850068200381340983642328560831999386127474723026723901414435540102987236304364862051095154333 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (46217478235448667285557196085750166789260850068200381340983642328560831999386127474723026723901414435540102987236304364862051095154333 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanP6) / (13 : Rat)) = N3.frac (46217478235448667285557196085750166789260850068200381340983642328560831999386127474723026723901414435540102987236304364862051095154333) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((15565860597491347457062828554459103303944429492144018386821304257226170075174595755752743158064556718528532941037760853185141387521179 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (46217478235448667285557196085750166789260850068200381340983642328560831999386127474723026723901414435540102987236304364862051095154333 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (244633620150780752093405033903567077309056144159697204003080161923129968766802042194198878592031347188060879465216778125362274548825917564067826743658953704657 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanH0) - ((q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanP6) / (13 : Rat))) = N3.frac (244633620150780752093405033903567077309056144159697204003080161923129968766802042194198878592031347188060879465216778125362274548825917564067826743658953704657) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((15565860597491347457062828554459103303944429492144018386821304257226170075174595755752743158064556718528532941037760853185141387521179 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (46217478235448667285557196085750166789260850068200381340983642328560831999386127474723026723901414435540102987236304364862051095154333 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (244633620150780752093434150914855409969446045193231226608157396258672935007046861888865871916190960448369954972052836016456664813707876435817689835848900934447 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanH0) + ((q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanP6) / (13 : Rat))) = N3.frac (244633620150780752093434150914855409969446045193231226608157396258672935007046861888865871916190960448369954972052836016456664813707876435817689835848900934447) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9569256087 : Int) * 1099511627776 - (19138512173 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G028082F04AtanUp - q11EdgeS001G028082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((244633620150780752093434150914855409969446045193231226608157396258672935007046861888865871916190960448369954972052836016456664813707876435817689835848900934447 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (244633620163564312406978139102363050625449061215271736002370453121441182756712759159332812130583613940414954593952327299398824934464735896224375364178159205167 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanH0) + ((q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G028082F04AtanUp - q11EdgeS001G028082F04AtanDown)) = N3.frac (244633620163564312406978139102363050625449061215271736002370453121441182756712759159332812130583613940414954593952327299398824934464735896224375364178159205167) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G028082F04AtanSeries.lo = N3.frac (244633620150780752093405033903567077309056144159697204003080161923129968766802042194198878592031347188060879465216778125362274548825917564067826743658953704657) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28f0e961524d94c3
  have hBridge52 : q11EdgeS001G028082F04AtanSeries.hi = N3.frac (244633620163564312406978139102363050625449061215271736002370453121441182756712759159332812130583613940414954593952327299398824934464735896224375364178159205167) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff0180d5fd2ab8ec
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (244633620150780752093405033903567077309056144159697204003080161923129968766802042194198878592031347188060879465216778125362274548825917564067826743658953704657 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (244633620150780752093405033903567077309056144159697204003080161923129968766802042194198878592031347188060879465216778125362274548825917564067826743658953704657 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanH0) - ((q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanP6) / (13 : Rat))) = q11EdgeS001G028082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (244633620163564312406978139102363050625449061215271736002370453121441182756712759159332812130583613940414954593952327299398824934464735896224375364178159205167 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (244633620163564312406978139102363050625449061215271736002370453121441182756712759159332812130583613940414954593952327299398824934464735896224375364178159205167 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanH0) + ((q11EdgeS001G028082F04AtanDown * q11EdgeS001G028082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G028082F04AtanUp - q11EdgeS001G028082F04AtanDown)) = q11EdgeS001G028082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1ddad3600fbe6440 : q11EdgeS001G028082F04AtanShifted.lo = N3.frac (244633620150780752093405033903567077309056144159697204003080161923129968766802042194198878592031347188060879465216778125362274548825917564067826743658953704657) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_416c049095286b23 : q11EdgeS001G028082F04AtanShifted.hi = N3.frac (244633620163564312406978139102363050625449061215271736002370453121441182756712759159332812130583613940414954593952327299398824934464735896224375364178159205167) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F04AtanShifted_exact : atanS q11EdgeS001G028082F04AtanReduced = q11EdgeS001G028082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G028082F04AtanReduced q11EdgeS001G028082F04AtanRatio q11EdgeS001G028082F04AtanIndex q11EdgeS001G028082F04AtanSeries q11EdgeS001G028082F04AtanShifted
    q11EdgeS001G028082F04AtanIndex_exact q11EdgeS001G028082F04AtanRatio_exact q11EdgeS001G028082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F04AtanSeries.lo = N3.frac (244633620150780752093405033903567077309056144159697204003080161923129968766802042194198878592031347188060879465216778125362274548825917564067826743658953704657) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28f0e961524d94c3
  have hBridge5 : q11EdgeS001G028082F04AtanSeries.hi = N3.frac (244633620163564312406978139102363050625449061215271736002370453121441182756712759159332812130583613940414954593952327299398824934464735896224375364178159205167) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff0180d5fd2ab8ec
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (244633620150780752093405033903567077309056144159697204003080161923129968766802042194198878592031347188060879465216778125362274548825917564067826743658953704657 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (244633620150780752093405033903567077309056144159697204003080161923129968766802042194198878592031347188060879465216778125362274548825917564067826743658953704657 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G028082F04AtanSeries.lo) = N3.frac (244633620150780752093405033903567077309056144159697204003080161923129968766802042194198878592031347188060879465216778125362274548825917564067826743658953704657) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (244633620163564312406978139102363050625449061215271736002370453121441182756712759159332812130583613940414954593952327299398824934464735896224375364178159205167 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (244633620163564312406978139102363050625449061215271736002370453121441182756712759159332812130583613940414954593952327299398824934464735896224375364178159205167 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G028082F04AtanSeries.hi) = N3.frac (244633620163564312406978139102363050625449061215271736002370453121441182756712759159332812130583613940414954593952327299398824934464735896224375364178159205167) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G028082F04AtanShifted.lo = N3.frac (244633620150780752093405033903567077309056144159697204003080161923129968766802042194198878592031347188060879465216778125362274548825917564067826743658953704657) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ddad3600fbe6440
  have hBridge17 : q11EdgeS001G028082F04AtanShifted.hi = N3.frac (244633620163564312406978139102363050625449061215271736002370453121441182756712759159332812130583613940414954593952327299398824934464735896224375364178159205167) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_416c049095286b23
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (244633620150780752093405033903567077309056144159697204003080161923129968766802042194198878592031347188060879465216778125362274548825917564067826743658953704657 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (244633620150780752093405033903567077309056144159697204003080161923129968766802042194198878592031347188060879465216778125362274548825917564067826743658953704657 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G028082F04AtanSeries.lo) = q11EdgeS001G028082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (244633620163564312406978139102363050625449061215271736002370453121441182756712759159332812130583613940414954593952327299398824934464735896224375364178159205167 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (244633620163564312406978139102363050625449061215271736002370453121441182756712759159332812130583613940414954593952327299398824934464735896224375364178159205167 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G028082F04AtanSeries.hi) = q11EdgeS001G028082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G028082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0738204958dbafa7 : q11EdgeS001G028082F04AtanPositive.lo = N3.frac (416449856326055930487817583932356204929095926717666017580225367850207951355569903373899555152055828859815375405123922977360149771985016427261221311840615160586879785590687437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10f115eb607b38f9 : q11EdgeS001G028082F04AtanPositive.hi = N3.frac (416449856326299757552023735346166612382127850516917007399963491459436625349988744480858820515340622152546827955058447326203087649134771974142164323556815123995182600353380659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F04AtanPositive_exact : atanP q11EdgeS001G028082F04AtanMagnitude = q11EdgeS001G028082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G028082F04AtanMagnitude q11EdgeS001G028082F04AtanReduced q11EdgeS001G028082F04AtanShifted q11EdgeS001G028082F04AtanPositive
    q11EdgeS001G028082F04AtanReduced_exact q11EdgeS001G028082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F04AtanMagnitude = N3.frac (34592145065105152881581) (602123863650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt7 : (1 : Int) * 602123863650000000000 < (34592145065105152881581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33990021201455152881580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G028082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G028082F04AtanShifted.lo = N3.frac (244633620150780752093405033903567077309056144159697204003080161923129968766802042194198878592031347188060879465216778125362274548825917564067826743658953704657) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ddad3600fbe6440
  have hBridge24 : q11EdgeS001G028082F04AtanShifted.hi = N3.frac (244633620163564312406978139102363050625449061215271736002370453121441182756712759159332812130583613940414954593952327299398824934464735896224375364178159205167) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_416c049095286b23
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (244633620163564312406978139102363050625449061215271736002370453121441182756712759159332812130583613940414954593952327299398824934464735896224375364178159205167 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (416449856326055930487817583932356204929095926717666017580225367850207951355569903373899555152055828859815375405123922977360149771985016427261221311840615160586879785590687437 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082F04AtanShifted.hi) = N3.frac (416449856326055930487817583932356204929095926717666017580225367850207951355569903373899555152055828859815375405123922977360149771985016427261221311840615160586879785590687437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (244633620150780752093405033903567077309056144159697204003080161923129968766802042194198878592031347188060879465216778125362274548825917564067826743658953704657 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (416449856326299757552023735346166612382127850516917007399963491459436625349988744480858820515340622152546827955058447326203087649134771974142164323556815123995182600353380659 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082F04AtanShifted.lo) = N3.frac (416449856326299757552023735346166612382127850516917007399963491459436625349988744480858820515340622152546827955058447326203087649134771974142164323556815123995182600353380659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G028082F04AtanPositive.lo = N3.frac (416449856326055930487817583932356204929095926717666017580225367850207951355569903373899555152055828859815375405123922977360149771985016427261221311840615160586879785590687437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0738204958dbafa7
  have hBridge46 : q11EdgeS001G028082F04AtanPositive.hi = N3.frac (416449856326299757552023735346166612382127850516917007399963491459436625349988744480858820515340622152546827955058447326203087649134771974142164323556815123995182600353380659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10f115eb607b38f9
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (416449856326055930487817583932356204929095926717666017580225367850207951355569903373899555152055828859815375405123922977360149771985016427261221311840615160586879785590687437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (416449856326055930487817583932356204929095926717666017580225367850207951355569903373899555152055828859815375405123922977360149771985016427261221311840615160586879785590687437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082F04AtanShifted.hi) = q11EdgeS001G028082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (416449856326299757552023735346166612382127850516917007399963491459436625349988744480858820515340622152546827955058447326203087649134771974142164323556815123995182600353380659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (416449856326299757552023735346166612382127850516917007399963491459436625349988744480858820515340622152546827955058447326203087649134771974142164323556815123995182600353380659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082F04AtanShifted.lo) = q11EdgeS001G028082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G028082F04AtanValue_exact : atanI q11EdgeS001G028082F04AtanArgument = q11EdgeS001G028082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G028082F04AtanArgument q11EdgeS001G028082F04AtanMagnitude q11EdgeS001G028082F04AtanPositive q11EdgeS001G028082F04AtanValue
    q11EdgeS001G028082F04AtanMagnitude_exact q11EdgeS001G028082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F04AtanArgument = N3.frac (34592145065105152881581) (602123863650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt7 : (0 : Int) * 602123863650000000000 ≤ (34592145065105152881581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34592145065105152881581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G028082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082F04AtanPositive.lo = N3.frac (416449856326055930487817583932356204929095926717666017580225367850207951355569903373899555152055828859815375405123922977360149771985016427261221311840615160586879785590687437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0738204958dbafa7
  have hBridge10 : q11EdgeS001G028082F04AtanPositive.hi = N3.frac (416449856326299757552023735346166612382127850516917007399963491459436625349988744480858820515340622152546827955058447326203087649134771974142164323556815123995182600353380659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10f115eb607b38f9
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1707972246527 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (416449856326055930487817583932356204929095926717666017580225367850207951355569903373899555152055828859815375405123922977360149771985016427261221311840615160586879785590687437 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 218002278729428317226783753308329655646720241578088339284851746401915067422172113028201579186983073532850048213754088876740987134672273753939867691907083723646613522703450112 rfl
  have hInt13 : (416449856326055930487817583932356204929095926717666017580225367850207951355569903373899555152055828859815375405123922977360149771985016427261221311840615160586879785590687437 : Int) * 1099511627776 < ((1707972246527 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 50088412057265701927296482861850714919822741992838666973829816645158290503370733016738241374508476937807571216293080938913906176435739937127738717662810676353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS001G028082F04AtanPositive.lo) = N3.frac (1707972246527) 1099511627776 := root129_rdn_cert (1707972246527 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1707972246529 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (416449856326299757552023735346166612382127850516917007399963491459436625349988744480858820515340622152546827955058447326203087649134771974142164323556815123995182600353380659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 218002280203883104303708382471082088087427324286630436653085662772341634132912848293660818184337785473607217800312006528059730495114990548843122398511854096898041201645584383 rfl
  have hInt17 : (416449856326299757552023735346166612382127850516917007399963491459436625349988744480858820515340622152546827955058447326203087649134771974142164323556815123995182600353380659 : Int) * 1099511627776 ≤ (1707972246529 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 50088410582810914850371853699098282479115659284296569605595900274731723792629997751279002377153764997050401629735163287595162815993023142224484011058040303101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS001G028082F04AtanPositive.hi) = N3.frac (1707972246529) 1099511627776 := root129_rup_cert (1707972246529 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G028082F04AtanValue.lo = N3.frac (1707972246527) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G028082F04AtanValue.hi = N3.frac (1707972246529) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1707972246527 : Int) * 1099511627776 = (1707972246527 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G028082F04AtanPositive.lo) = q11EdgeS001G028082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1707972246529 : Int) * 1099511627776 = (1707972246529 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G028082F04AtanPositive.hi) = q11EdgeS001G028082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G028082F04 : EV := ⟨⟨((7271990868687 : Rat) / 1099511627776), ((3635995434461 : Rat) / 549755813888)⟩, ⟨((530948279875 : Rat) / 274877906944), ((1061896559767 : Rat) / 549755813888)⟩, ⟨((1707972246527 : Rat) / 1099511627776), ((1707972246529 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G028082F04AtU_exact : edge q11EdgeS001G028082F04U q11EdgeS001G028082Y = q11EdgeS001G028082F04 := by
  refine q11Edge082_exact q11EdgeS001G028082F04U q11EdgeS001G028082Y q11EdgeS001G028082F04LogArgument q11EdgeS001G028082F04AtanArgument q11EdgeS001G028082F04LogValue q11EdgeS001G028082F04AtanValue q11EdgeS001G028082F04
    q11EdgeS001G028082F04LogArgument_exact q11EdgeS001G028082F04AtanArgument_exact q11EdgeS001G028082F04LogValue_exact q11EdgeS001G028082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F04U = N3.frac (34592145065105152881581) (5013827087476470845000) := rfl
  have hBridge5 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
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
  have hInt17 : 0 < (5013827087476470845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5013827087476470844999 rfl
  have hInt18 : (0 : Int) * 5013827087476470845000 ≤ (34592145065105152881581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34592145065105152881581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G028082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002765417495294169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002765417495294168 rfl
  have hInt22 : (0 : Int) * 1002765417495294169 ≤ (120424772730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120424772730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G028082F04LogValue.lo = N3.frac (530948279875) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G028082F04LogValue.hi = N3.frac (1061896559767) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (530948279875 : Int) * (274877906944 : Int) = (530948279875 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F04LogValue.lo) = N3.frac (530948279875) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1061896559767 : Int) * (549755813888 : Int) = (1061896559767 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F04LogValue.hi) = N3.frac (1061896559767) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G028082F04AtanValue.lo = N3.frac (1707972246527) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G028082F04AtanValue.hi = N3.frac (1707972246529) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((530948279875 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (256070372931 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F04LogValue.lo) - (1 : Rat)) = N3.frac (256070372931) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1378190295584663900721439047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34592145065105152881581 : Int) * (256070372931 : Int) * (1378190295584663900721439047680000 : Int) = (8858023487304727773116215950883911 : Int) * 5013827087476470845000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F04LogValue.lo) - (1 : Rat))) = N3.frac (8858023487304727773116215950883911) (1378190295584663900721439047680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8613689347404149379508994048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (120424772730000000 : Int) * (1707972246527 : Int) * (8613689347404149379508994048 : Int) = (1606891950134074271943046875 : Int) * 1002765417495294169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G028082Y * q11EdgeS001G028082F04AtanValue.lo) = N3.frac (1606891950134074271943046875) (8613689347404149379508994048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1378190295584663900721439047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8613689347404149379508994048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1378190295584663900721439047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((8858023487304727773116215950883911 : Int) * 8613689347404149379508994048 + (1606891950134074271943046875 : Int) * 1378190295584663900721439047680000) * (1378190295584663900721439047680000 : Int) = (9115126199326179656627103450883911 : Int) * 1378190295584663900721439047680000 * 8613689347404149379508994048 := rfl
  have hBridge57 : ((q11EdgeS001G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F04AtanValue.lo)) = N3.frac (9115126199326179656627103450883911) (1378190295584663900721439047680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1061896559767 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (512140745879 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F04LogValue.hi) - (1 : Rat)) = N3.frac (512140745879) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2756380591169327801442878095360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34592145065105152881581 : Int) * (512140745879 : Int) * (2756380591169327801442878095360000 : Int) = (17716046975197522012339219500754699 : Int) * 5013827087476470845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F04LogValue.hi) - (1 : Rat))) = N3.frac (17716046975197522012339219500754699) (2756380591169327801442878095360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8613689347404149379508994048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (120424772730000000 : Int) * (1707972246529 : Int) * (8613689347404149379508994048 : Int) = (1606891950135955909016953125 : Int) * 1002765417495294169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G028082Y * q11EdgeS001G028082F04AtanValue.hi) = N3.frac (1606891950135955909016953125) (8613689347404149379508994048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2756380591169327801442878095360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8613689347404149379508994048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2756380591169327801442878095360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((17716046975197522012339219500754699 : Int) * 8613689347404149379508994048 + (1606891950135955909016953125 : Int) * 2756380591169327801442878095360000) * (2756380591169327801442878095360000 : Int) = (18230252399241027903224644500754699 : Int) * 2756380591169327801442878095360000 * 8613689347404149379508994048 := rfl
  have hBridge77 : ((q11EdgeS001G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F04AtanValue.hi)) = N3.frac (18230252399241027903224644500754699) (2756380591169327801442878095360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1378190295584663900721439047680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7271990868687 : Int) * 1378190295584663900721439047680000 ≤ (9115126199326179656627103450883911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78688667255794778110637622951936 rfl
  have hInt80 : (9115126199326179656627103450883911 : Int) * 1099511627776 < ((7271990868687 : Int)+1) * 1378190295584663900721439047680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1299501628328869122610801424728063 rfl
  have hBridge81 : (rdn ((q11EdgeS001G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F04AtanValue.lo))) = N3.frac (7271990868687) 1099511627776 := root129_rdn_cert (7271990868687 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2756380591169327801442878095360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7271990868922 : Int)-1) * 2756380591169327801442878095360000 < (18230252399241027903224644500754699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2412278579887436199682059664359423 rfl
  have hInt84 : (18230252399241027903224644500754699 : Int) * 1099511627776 ≤ (7271990868922 : Int) * 2756380591169327801442878095360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344102011281891601760818431000576 rfl
  have hBridge85 : (rup ((q11EdgeS001G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F04AtanValue.hi))) = N3.frac (7271990868922) 1099511627776 := root129_rup_cert (7271990868922 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G028082F04.g.lo = N3.frac (7271990868687) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7271990868687 : Int) * 1099511627776 = (7271990868687 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F04AtanValue.lo))) = q11EdgeS001G028082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G028082F04.g.hi = N3.frac (3635995434461) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7271990868922 : Int) * 549755813888 = (3635995434461 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F04AtanValue.hi))) = q11EdgeS001G028082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G028082F04.l.lo = N3.frac (530948279875) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (530948279875 : Int) * 274877906944 = (530948279875 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F04LogValue.lo) = q11EdgeS001G028082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G028082F04.l.hi = N3.frac (1061896559767) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1061896559767 : Int) * 549755813888 = (1061896559767 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F04LogValue.hi) = q11EdgeS001G028082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G028082F04.a.lo = N3.frac (1707972246527) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1707972246527 : Int) * 1099511627776 = (1707972246527 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G028082F04AtanValue.lo = q11EdgeS001G028082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G028082F04.a.hi = N3.frac (1707972246529) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1707972246529 : Int) * 1099511627776 = (1707972246529 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G028082F04AtanValue.hi = q11EdgeS001G028082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G028082F04_exact : edge (q11EdgeS001G028082X + frequencyEdge 4) q11EdgeS001G028082Y = q11EdgeS001G028082F04 := by
  rw [q11EdgeS001G028082F04U_exact]
  exact q11EdgeS001G028082F04AtU_exact

end Li2Lean.P0.Q11Data
end
