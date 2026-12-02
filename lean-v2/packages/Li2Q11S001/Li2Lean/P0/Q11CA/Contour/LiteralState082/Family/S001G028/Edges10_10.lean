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
def q11EdgeS001G028082F01U : Rat := ((19550663802675740346581 : Rat) / 5013827087476470845000)
def q11EdgeS001G028082F01LogArgument : Rat := ((382591008272432243662683307337921409998389561 : Rat) / 25138462063112790426880581496135014025000000)
def q11EdgeS001G028082F01AtanArgument : Rat := ((19550663802675740346581 : Rat) / 602123863650000000000)
theorem q11EdgeS001G028082F01U_exact : q11EdgeS001G028082X + frequencyEdge 1 = q11EdgeS001G028082F01U := by
  have hBridge1 : q11EdgeS001G028082X = N3.frac (12029923171461034079081) (5013827087476470845000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029923171461034079081 : Int) * 2 + (3 : Int) * 5013827087476470845000) * (5013827087476470845000 : Int) = (19550663802675740346581 : Int) * 5013827087476470845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G028082X + frequencyEdge 1) = N3.frac (19550663802675740346581) (5013827087476470845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G028082F01U = N3.frac (19550663802675740346581) (5013827087476470845000) := rfl
  have hInt9 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19550663802675740346581 : Int) * 5013827087476470845000 = (19550663802675740346581 : Int) * 5013827087476470845000 := rfl
  have hBridge12 : (q11EdgeS001G028082X + frequencyEdge 1) = q11EdgeS001G028082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G028082F01LogArgument_exact : q11EdgeS001G028082F01U ^ 2 + q11EdgeS001G028082Y ^ 2 = q11EdgeS001G028082F01LogArgument := by
  have hBridge1 : q11EdgeS001G028082F01U = N3.frac (19550663802675740346581) (5013827087476470845000) := rfl
  have hInt2 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19550663802675740346581 : Int) * (19550663802675740346581 : Int) * (25138462063112790426880581496135014025000000 : Int) = (382228455125255439871360807337921409998389561 : Int) * 5013827087476470845000 * 5013827087476470845000 := rfl
  have hBridge6 : (q11EdgeS001G028082F01U * q11EdgeS001G028082F01U) = N3.frac (382228455125255439871360807337921409998389561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F01U ^ 2) = (q11EdgeS001G028082F01U * q11EdgeS001G028082F01U) := pow_two q11EdgeS001G028082F01U
  have hBridge8 : (q11EdgeS001G028082F01U ^ 2) = N3.frac (382228455125255439871360807337921409998389561) (25138462063112790426880581496135014025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((382228455125255439871360807337921409998389561 : Int) * 1005538482524511617075223259845400561 + (14502125887072151652900000000000000 : Int) * 25138462063112790426880581496135014025000000) * (25138462063112790426880581496135014025000000 : Int) = (382591008272432243662683307337921409998389561 : Int) * 25138462063112790426880581496135014025000000 * 1005538482524511617075223259845400561 := rfl
  have hBridge21 : ((q11EdgeS001G028082F01U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = N3.frac (382591008272432243662683307337921409998389561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G028082F01LogArgument = N3.frac (382591008272432243662683307337921409998389561) (25138462063112790426880581496135014025000000) := rfl
  have hInt23 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (382591008272432243662683307337921409998389561 : Int) * 25138462063112790426880581496135014025000000 = (382591008272432243662683307337921409998389561 : Int) * 25138462063112790426880581496135014025000000 := rfl
  have hBridge26 : ((q11EdgeS001G028082F01U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = q11EdgeS001G028082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G028082F01AtanArgument_exact : q11EdgeS001G028082F01U / q11EdgeS001G028082Y = q11EdgeS001G028082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G028082F01U = N3.frac (19550663802675740346581) (5013827087476470845000) := rfl
  have hBridge2 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (120424772730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19550663802675740346581 : Int) * 1002765417495294169 * (602123863650000000000 : Int) = (19550663802675740346581 : Int) * 5013827087476470845000 * (120424772730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G028082F01U / q11EdgeS001G028082Y) = N3.frac (19550663802675740346581) (602123863650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G028082F01AtanArgument = N3.frac (19550663802675740346581) (602123863650000000000) := rfl
  have hInt10 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19550663802675740346581 : Int) * 602123863650000000000 = (19550663802675740346581 : Int) * 602123863650000000000 := rfl
  have hBridge13 : (q11EdgeS001G028082F01U / q11EdgeS001G028082Y) = q11EdgeS001G028082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G028082F01LogK : Int := 4
def q11EdgeS001G028082F01LogDown : Rat := ((1045865647085 : Rat) / 1099511627776)
def q11EdgeS001G028082F01LogUp : Rat := ((522932823543 : Rat) / 549755813888)
def q11EdgeS001G028082F01LogY : Rat := ((-53645980691 : Rat) / 2145377274861)
theorem q11EdgeS001G028082F01LogK_exact : logRed q11EdgeS001G028082F01LogArgument = q11EdgeS001G028082F01LogK := by
  have hBridge1 : q11EdgeS001G028082F01LogArgument = N3.frac (382591008272432243662683307337921409998389561) (25138462063112790426880581496135014025000000) := rfl
  have hInt2 : (25138462063112790426880581496135014025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2617551886317730187048087664160873151148041 : Int) * 382591008272432243662683307337921409998389561 + (-39837433685380423452223011821626329157607212 : Int) * 25138462063112790426880581496135014025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G028082F01LogArgument.num = (382591008272432243662683307337921409998389561 : Int) ∧ q11EdgeS001G028082F01LogArgument.den = (25138462063112790426880581496135014025000000 : Nat) := N3.canonical hInt2 (2617551886317730187048087664160873151148041) (-39837433685380423452223011821626329157607212) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 382591008272432243662683307337921409998389561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (382591008272432243662683307337921409998389561 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 382591008272432243662683307337921409998389561 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25138462063112790426880581496135014025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25138462063112790426880581496135014025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25138462063112790426880581496135014025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (402215393009804646830089303938160224400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (382591008272432243662683307337921409998389561 : Int) * 1 * (402215393009804646830089303938160224400000000 : Int) = (382591008272432243662683307337921409998389561 : Int) * 25138462063112790426880581496135014025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G028082F01LogArgument / pow2z (4 : Int)) = N3.frac (382591008272432243662683307337921409998389561) (402215393009804646830089303938160224400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (402215393009804646830089303938160224400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402215393009804646830089303938160224399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (382591008272432243662683307337921409998389561 : Int) * 3 ≤ (4 : Int) * 402215393009804646830089303938160224400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 461088547221921856332307293738876667604831317 rfl
  have hBridge42 : (q11EdgeS001G028082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (402215393009804646830089303938160224400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402215393009804646830089303938160224399999999 rfl
  have hInt45 : (2 : Int) * 402215393009804646830089303938160224400000000 ≤ (382591008272432243662683307337921409998389561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343342238797687437327871314137443781195168683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G028082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G028082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G028082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 382591008272432243662683307337921409998389561 : Int) - (Nat.log2 25138462063112790426880581496135014025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G028082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G028082F01LogDown_exact : rdn (q11EdgeS001G028082F01LogArgument / pow2z q11EdgeS001G028082F01LogK) = q11EdgeS001G028082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G028082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G028082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F01LogArgument = N3.frac (382591008272432243662683307337921409998389561) (25138462063112790426880581496135014025000000) := rfl
  have hInt10 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (402215393009804646830089303938160224400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382591008272432243662683307337921409998389561 : Int) * 1 * (402215393009804646830089303938160224400000000 : Int) = (382591008272432243662683307337921409998389561 : Int) * 25138462063112790426880581496135014025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F01LogArgument / pow2z q11EdgeS001G028082F01LogK) = N3.frac (382591008272432243662683307337921409998389561) (402215393009804646830089303938160224400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (402215393009804646830089303938160224400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1045865647085 : Int) * 402215393009804646830089303938160224400000000 ≤ (382591008272432243662683307337921409998389561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336135189833539607480072883175581879676046336 rfl
  have hInt18 : (382591008272432243662683307337921409998389561 : Int) * 1099511627776 < ((1045865647085 : Int)+1) * 402215393009804646830089303938160224400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66080203176265039350016420762578344723953663 rfl
  have hBridge19 : (rdn (q11EdgeS001G028082F01LogArgument / pow2z q11EdgeS001G028082F01LogK)) = N3.frac (1045865647085) 1099511627776 := root129_rdn_cert (1045865647085 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082F01LogDown = N3.frac (1045865647085) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1045865647085 : Int) * 1099511627776 = (1045865647085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G028082F01LogArgument / pow2z q11EdgeS001G028082F01LogK)) = q11EdgeS001G028082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082F01LogUp_exact : rup (q11EdgeS001G028082F01LogArgument / pow2z q11EdgeS001G028082F01LogK) = q11EdgeS001G028082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G028082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G028082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F01LogArgument = N3.frac (382591008272432243662683307337921409998389561) (25138462063112790426880581496135014025000000) := rfl
  have hInt10 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (402215393009804646830089303938160224400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382591008272432243662683307337921409998389561 : Int) * 1 * (402215393009804646830089303938160224400000000 : Int) = (382591008272432243662683307337921409998389561 : Int) * 25138462063112790426880581496135014025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F01LogArgument / pow2z q11EdgeS001G028082F01LogK) = N3.frac (382591008272432243662683307337921409998389561) (402215393009804646830089303938160224400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (402215393009804646830089303938160224400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1045865647086 : Int)-1) * 402215393009804646830089303938160224400000000 < (382591008272432243662683307337921409998389561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 336135189833539607480072883175581879676046335 rfl
  have hInt18 : (382591008272432243662683307337921409998389561 : Int) * 1099511627776 ≤ (1045865647086 : Int) * 402215393009804646830089303938160224400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66080203176265039350016420762578344723953664 rfl
  have hBridge19 : (rup (q11EdgeS001G028082F01LogArgument / pow2z q11EdgeS001G028082F01LogK)) = N3.frac (1045865647086) 1099511627776 := root129_rup_cert (1045865647086 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082F01LogUp = N3.frac (522932823543) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1045865647086 : Int) * 549755813888 = (522932823543 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G028082F01LogArgument / pow2z q11EdgeS001G028082F01LogK)) = q11EdgeS001G028082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082F01LogY_exact : logCoordinate q11EdgeS001G028082F01LogDown = q11EdgeS001G028082F01LogY := by
  have hBridge1 : q11EdgeS001G028082F01LogDown = N3.frac (1045865647085) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1045865647085 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-53645980691 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G028082F01LogDown - (1 : Rat)) = N3.frac (-53645980691) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1045865647085 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2145377274861 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G028082F01LogDown + (1 : Rat)) = N3.frac (2145377274861) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-53645980691 : Int) * 1099511627776 * (2145377274861 : Int) = (-53645980691 : Int) * 1099511627776 * (2145377274861 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G028082F01LogDown - (1 : Rat)) / (q11EdgeS001G028082F01LogDown + (1 : Rat))) = N3.frac (-53645980691) (2145377274861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G028082F01LogDown = ((q11EdgeS001G028082F01LogDown - (1 : Rat)) / (q11EdgeS001G028082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G028082F01LogDown = N3.frac (-53645980691) (2145377274861) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G028082F01LogY = N3.frac (-53645980691) (2145377274861) := rfl
  have hInt23 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-53645980691 : Int) * 2145377274861 = (-53645980691 : Int) * 2145377274861 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G028082F01LogDown = q11EdgeS001G028082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G028082F01LogH0 : Rat := ((29459425067849943532785516742156197062589453637966528643668548923840605750025502481883425920818352796546114850269127148835076 : Rat) / 29453284020170003967354321785101524213866164964440743949620003295347314955551730169681440977657026016647637054808538913443755)
def q11EdgeS001G028082F01LogH1 : Rat := ((2133870656893116785316989178602068406858644339182860484063792875365805228334946318259824257875286641 : Rat) / 6399210160585669517153022364754823823356422439003632828902069970996645674915055457341866363346119155)
def q11EdgeS001G028082F01LogH2 : Rat := ((278190972694401166884299770773725524578903964299522153546234280941712095776 : Rat) / 1390333609362536137997054285521350351976924044798739603118308835440841826555)
def q11EdgeS001G028082F01LogH3 : Rat := ((8634851795742419528579255371429273760602491191653 : Rat) / 60414566698529631815170168250368018960091472625191)
def q11EdgeS001G028082F01LogH4 : Rat := ((625370138118380376195060 : Rat) / 5625453351821124240918059)
def q11EdgeS001G028082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082F01LogP1 : Rat := ((2877891244299144837481 : Rat) / 4602643651490010742569321)
def q11EdgeS001G028082F01LogP2 : Rat := ((8282258014013680153038233466519533902425361 : Rat) / 21184328582601299467657071983895279375616490401041)
def q11EdgeS001G028082F01LogP3 : Rat := ((23835437821556394136223144260415671331472418009391988328077755641 : Rat) / 97503915461788248638754456387211583125654413531340179958946333914033063161)
def q11EdgeS001G028082F01LogP4 : Rat := ((68595797810693829310267498299555970190159157358695940338978836190431776524358175980321 : Rat) / 448775777495618381722419750255533099300320534683371652935989322641323203175861032073325693013883681)
def q11EdgeS001G028082F01LogP5 : Rat := ((197411245915110219724808933826946540801641168486007655753484586868552222240500382329174159800790723399211401 : Rat) / 2065554983232701576931342047266860139673731049454285939324000231102279230649082375536101055575947279089574546700858573150601)
def q11EdgeS001G028082F01LogP6 : Rat := ((568128096145281023717141092035325030082570665942392251814745214040861760680909593715678520809731575425568671729422362435707320881 : Rat) / 9507013530379549499792347023747877618691433220996100864398902478620122089488642064010159955068965645564697100305027096932289791453117777480615311921)
theorem q11EdgeS001G028082F01LogH6_exact : hsum (q11EdgeS001G028082F01LogY ^ 2) 6 0 = q11EdgeS001G028082F01LogH6 := by
  have hBridge1 : q11EdgeS001G028082F01LogY = N3.frac (-53645980691) (2145377274861) := rfl
  have hInt2 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53645980691 : Int) * (-53645980691 : Int) * (4602643651490010742569321 : Int) = (2877891244299144837481 : Int) * 2145377274861 * 2145377274861 := rfl
  have hBridge6 : (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) = N3.frac (2877891244299144837481) (4602643651490010742569321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F01LogY ^ 2) = (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) := pow_two q11EdgeS001G028082F01LogY
  have hBridge8 : (q11EdgeS001G028082F01LogY ^ 2) = N3.frac (2877891244299144837481) (4602643651490010742569321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G028082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G028082F01LogH5_exact : hsum (q11EdgeS001G028082F01LogY ^ 2) 5 1 = q11EdgeS001G028082F01LogH5 := by
  have hBridge1 : q11EdgeS001G028082F01LogY = N3.frac (-53645980691) (2145377274861) := rfl
  have hInt2 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53645980691 : Int) * (-53645980691 : Int) * (4602643651490010742569321 : Int) = (2877891244299144837481 : Int) * 2145377274861 * 2145377274861 := rfl
  have hBridge6 : (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) = N3.frac (2877891244299144837481) (4602643651490010742569321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F01LogY ^ 2) = (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) := pow_two q11EdgeS001G028082F01LogY
  have hBridge8 : (q11EdgeS001G028082F01LogY ^ 2) = N3.frac (2877891244299144837481) (4602643651490010742569321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2877891244299144837481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4602643651490010742569321 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G028082F01LogY ^ 2) * q11EdgeS001G028082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082F01LogY ^ 2) * q11EdgeS001G028082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082F01LogY ^ 2) * q11EdgeS001G028082F01LogH6)) = q11EdgeS001G028082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F01LogY ^ 2) 5 0 q11EdgeS001G028082F01LogH6 q11EdgeS001G028082F01LogH5 q11EdgeS001G028082F01LogH6_exact hBridge32
theorem q11EdgeS001G028082F01LogH4_exact : hsum (q11EdgeS001G028082F01LogY ^ 2) 4 2 = q11EdgeS001G028082F01LogH4 := by
  have hBridge1 : q11EdgeS001G028082F01LogY = N3.frac (-53645980691) (2145377274861) := rfl
  have hInt2 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53645980691 : Int) * (-53645980691 : Int) * (4602643651490010742569321 : Int) = (2877891244299144837481 : Int) * 2145377274861 * 2145377274861 := rfl
  have hBridge6 : (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) = N3.frac (2877891244299144837481) (4602643651490010742569321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F01LogY ^ 2) = (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) := pow_two q11EdgeS001G028082F01LogY
  have hBridge8 : (q11EdgeS001G028082F01LogY ^ 2) = N3.frac (2877891244299144837481) (4602643651490010742569321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F01LogH4 = N3.frac (625370138118380376195060) (5625453351821124240918059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50629080166390118168262531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2877891244299144837481 : Int) * (1 : Int) * (50629080166390118168262531 : Int) = (2877891244299144837481 : Int) * 4602643651490010742569321 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G028082F01LogY ^ 2) * q11EdgeS001G028082F01LogH5) = N3.frac (2877891244299144837481) (50629080166390118168262531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50629080166390118168262531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5625453351821124240918059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50629080166390118168262531 + (2877891244299144837481 : Int) * 9) * (5625453351821124240918059 : Int) = (625370138118380376195060 : Int) * 9 * 50629080166390118168262531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082F01LogY ^ 2) * q11EdgeS001G028082F01LogH5)) = N3.frac (625370138118380376195060) (5625453351821124240918059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5625453351821124240918059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5625453351821124240918059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (625370138118380376195060 : Int) * 5625453351821124240918059 = (625370138118380376195060 : Int) * 5625453351821124240918059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082F01LogY ^ 2) * q11EdgeS001G028082F01LogH5)) = q11EdgeS001G028082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F01LogY ^ 2) 4 1 q11EdgeS001G028082F01LogH5 q11EdgeS001G028082F01LogH4 q11EdgeS001G028082F01LogH5_exact hBridge32
theorem q11EdgeS001G028082F01LogH3_exact : hsum (q11EdgeS001G028082F01LogY ^ 2) 3 3 = q11EdgeS001G028082F01LogH3 := by
  have hBridge1 : q11EdgeS001G028082F01LogY = N3.frac (-53645980691) (2145377274861) := rfl
  have hInt2 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53645980691 : Int) * (-53645980691 : Int) * (4602643651490010742569321 : Int) = (2877891244299144837481 : Int) * 2145377274861 * 2145377274861 := rfl
  have hBridge6 : (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) = N3.frac (2877891244299144837481) (4602643651490010742569321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F01LogY ^ 2) = (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) := pow_two q11EdgeS001G028082F01LogY
  have hBridge8 : (q11EdgeS001G028082F01LogY ^ 2) = N3.frac (2877891244299144837481) (4602643651490010742569321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F01LogH3 = N3.frac (8634851795742419528579255371429273760602491191653) (60414566698529631815170168250368018960091472625191) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F01LogH4 = N3.frac (625370138118380376195060) (5625453351821124240918059) := rfl
  have hInt19 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5625453351821124240918059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8630652385504233116452881178624002708584496089313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2877891244299144837481 : Int) * (625370138118380376195060 : Int) * (8630652385504233116452881178624002708584496089313 : Int) = (599915748312344589482027543610150288285014620 : Int) * 4602643651490010742569321 * 5625453351821124240918059 := rfl
  have hBridge23 : ((q11EdgeS001G028082F01LogY ^ 2) * q11EdgeS001G028082F01LogH4) = N3.frac (599915748312344589482027543610150288285014620) (8630652385504233116452881178624002708584496089313) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8630652385504233116452881178624002708584496089313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (60414566698529631815170168250368018960091472625191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8630652385504233116452881178624002708584496089313 + (599915748312344589482027543610150288285014620 : Int) * 7) * (60414566698529631815170168250368018960091472625191 : Int) = (8634851795742419528579255371429273760602491191653 : Int) * 7 * 8630652385504233116452881178624002708584496089313 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082F01LogY ^ 2) * q11EdgeS001G028082F01LogH4)) = N3.frac (8634851795742419528579255371429273760602491191653) (60414566698529631815170168250368018960091472625191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60414566698529631815170168250368018960091472625191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60414566698529631815170168250368018960091472625191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8634851795742419528579255371429273760602491191653 : Int) * 60414566698529631815170168250368018960091472625191 = (8634851795742419528579255371429273760602491191653 : Int) * 60414566698529631815170168250368018960091472625191 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082F01LogY ^ 2) * q11EdgeS001G028082F01LogH4)) = q11EdgeS001G028082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F01LogY ^ 2) 3 2 q11EdgeS001G028082F01LogH4 q11EdgeS001G028082F01LogH3 q11EdgeS001G028082F01LogH4_exact hBridge32
theorem q11EdgeS001G028082F01LogH2_exact : hsum (q11EdgeS001G028082F01LogY ^ 2) 2 4 = q11EdgeS001G028082F01LogH2 := by
  have hBridge1 : q11EdgeS001G028082F01LogY = N3.frac (-53645980691) (2145377274861) := rfl
  have hInt2 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53645980691 : Int) * (-53645980691 : Int) * (4602643651490010742569321 : Int) = (2877891244299144837481 : Int) * 2145377274861 * 2145377274861 := rfl
  have hBridge6 : (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) = N3.frac (2877891244299144837481) (4602643651490010742569321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F01LogY ^ 2) = (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) := pow_two q11EdgeS001G028082F01LogY
  have hBridge8 : (q11EdgeS001G028082F01LogY ^ 2) = N3.frac (2877891244299144837481) (4602643651490010742569321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F01LogH2 = N3.frac (278190972694401166884299770773725524578903964299522153546234280941712095776) (1390333609362536137997054285521350351976924044798739603118308835440841826555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F01LogH3 = N3.frac (8634851795742419528579255371429273760602491191653) (60414566698529631815170168250368018960091472625191) := rfl
  have hInt19 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60414566698529631815170168250368018960091472625191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (278066721872507227599410857104270070395384808959747920623661767088168365311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2877891244299144837481 : Int) * (8634851795742419528579255371429273760602491191653 : Int) * (278066721872507227599410857104270070395384808959747920623661767088168365311 : Int) = (24850164378787856977782733891090836703831067954846584514502770708746093 : Int) * 4602643651490010742569321 * 60414566698529631815170168250368018960091472625191 := rfl
  have hBridge23 : ((q11EdgeS001G028082F01LogY ^ 2) * q11EdgeS001G028082F01LogH3) = N3.frac (24850164378787856977782733891090836703831067954846584514502770708746093) (278066721872507227599410857104270070395384808959747920623661767088168365311) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (278066721872507227599410857104270070395384808959747920623661767088168365311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1390333609362536137997054285521350351976924044798739603118308835440841826555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 278066721872507227599410857104270070395384808959747920623661767088168365311 + (24850164378787856977782733891090836703831067954846584514502770708746093 : Int) * 5) * (1390333609362536137997054285521350351976924044798739603118308835440841826555 : Int) = (278190972694401166884299770773725524578903964299522153546234280941712095776 : Int) * 5 * 278066721872507227599410857104270070395384808959747920623661767088168365311 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082F01LogY ^ 2) * q11EdgeS001G028082F01LogH3)) = N3.frac (278190972694401166884299770773725524578903964299522153546234280941712095776) (1390333609362536137997054285521350351976924044798739603118308835440841826555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1390333609362536137997054285521350351976924044798739603118308835440841826555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1390333609362536137997054285521350351976924044798739603118308835440841826555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (278190972694401166884299770773725524578903964299522153546234280941712095776 : Int) * 1390333609362536137997054285521350351976924044798739603118308835440841826555 = (278190972694401166884299770773725524578903964299522153546234280941712095776 : Int) * 1390333609362536137997054285521350351976924044798739603118308835440841826555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082F01LogY ^ 2) * q11EdgeS001G028082F01LogH3)) = q11EdgeS001G028082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F01LogY ^ 2) 2 3 q11EdgeS001G028082F01LogH3 q11EdgeS001G028082F01LogH2 q11EdgeS001G028082F01LogH3_exact hBridge32
theorem q11EdgeS001G028082F01LogH1_exact : hsum (q11EdgeS001G028082F01LogY ^ 2) 1 5 = q11EdgeS001G028082F01LogH1 := by
  have hBridge1 : q11EdgeS001G028082F01LogY = N3.frac (-53645980691) (2145377274861) := rfl
  have hInt2 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53645980691 : Int) * (-53645980691 : Int) * (4602643651490010742569321 : Int) = (2877891244299144837481 : Int) * 2145377274861 * 2145377274861 := rfl
  have hBridge6 : (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) = N3.frac (2877891244299144837481) (4602643651490010742569321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F01LogY ^ 2) = (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) := pow_two q11EdgeS001G028082F01LogY
  have hBridge8 : (q11EdgeS001G028082F01LogY ^ 2) = N3.frac (2877891244299144837481) (4602643651490010742569321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F01LogH1 = N3.frac (2133870656893116785316989178602068406858644339182860484063792875365805228334946318259824257875286641) (6399210160585669517153022364754823823356422439003632828902069970996645674915055457341866363346119155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F01LogH2 = N3.frac (278190972694401166884299770773725524578903964299522153546234280941712095776) (1390333609362536137997054285521350351976924044798739603118308835440841826555) := rfl
  have hInt19 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1390333609362536137997054285521350351976924044798739603118308835440841826555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6399210160585669517153022364754823823356422439003632828902069970996645674915055457341866363346119155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2877891244299144837481 : Int) * (278190972694401166884299770773725524578903964299522153546234280941712095776 : Int) * (6399210160585669517153022364754823823356422439003632828902069970996645674915055457341866363346119155 : Int) = (800603364560279599315057017127132406503526181649541096436218366923336696594499145868803426580256 : Int) * 4602643651490010742569321 * 1390333609362536137997054285521350351976924044798739603118308835440841826555 := rfl
  have hBridge23 : ((q11EdgeS001G028082F01LogY ^ 2) * q11EdgeS001G028082F01LogH2) = N3.frac (800603364560279599315057017127132406503526181649541096436218366923336696594499145868803426580256) (6399210160585669517153022364754823823356422439003632828902069970996645674915055457341866363346119155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6399210160585669517153022364754823823356422439003632828902069970996645674915055457341866363346119155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6399210160585669517153022364754823823356422439003632828902069970996645674915055457341866363346119155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6399210160585669517153022364754823823356422439003632828902069970996645674915055457341866363346119155 + (800603364560279599315057017127132406503526181649541096436218366923336696594499145868803426580256 : Int) * 3) * (6399210160585669517153022364754823823356422439003632828902069970996645674915055457341866363346119155 : Int) = (2133870656893116785316989178602068406858644339182860484063792875365805228334946318259824257875286641 : Int) * 3 * 6399210160585669517153022364754823823356422439003632828902069970996645674915055457341866363346119155 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082F01LogY ^ 2) * q11EdgeS001G028082F01LogH2)) = N3.frac (2133870656893116785316989178602068406858644339182860484063792875365805228334946318259824257875286641) (6399210160585669517153022364754823823356422439003632828902069970996645674915055457341866363346119155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6399210160585669517153022364754823823356422439003632828902069970996645674915055457341866363346119155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6399210160585669517153022364754823823356422439003632828902069970996645674915055457341866363346119155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2133870656893116785316989178602068406858644339182860484063792875365805228334946318259824257875286641 : Int) * 6399210160585669517153022364754823823356422439003632828902069970996645674915055457341866363346119155 = (2133870656893116785316989178602068406858644339182860484063792875365805228334946318259824257875286641 : Int) * 6399210160585669517153022364754823823356422439003632828902069970996645674915055457341866363346119155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082F01LogY ^ 2) * q11EdgeS001G028082F01LogH2)) = q11EdgeS001G028082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F01LogY ^ 2) 1 4 q11EdgeS001G028082F01LogH2 q11EdgeS001G028082F01LogH1 q11EdgeS001G028082F01LogH2_exact hBridge32
theorem q11EdgeS001G028082F01LogH0_exact : hsum (q11EdgeS001G028082F01LogY ^ 2) 0 6 = q11EdgeS001G028082F01LogH0 := by
  have hBridge1 : q11EdgeS001G028082F01LogY = N3.frac (-53645980691) (2145377274861) := rfl
  have hInt2 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53645980691 : Int) * (-53645980691 : Int) * (4602643651490010742569321 : Int) = (2877891244299144837481 : Int) * 2145377274861 * 2145377274861 := rfl
  have hBridge6 : (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) = N3.frac (2877891244299144837481) (4602643651490010742569321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F01LogY ^ 2) = (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) := pow_two q11EdgeS001G028082F01LogY
  have hBridge8 : (q11EdgeS001G028082F01LogY ^ 2) = N3.frac (2877891244299144837481) (4602643651490010742569321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F01LogH0 = N3.frac (29459425067849943532785516742156197062589453637966528643668548923840605750025502481883425920818352796546114850269127148835076) (29453284020170003967354321785101524213866164964440743949620003295347314955551730169681440977657026016647637054808538913443755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F01LogH1 = N3.frac (2133870656893116785316989178602068406858644339182860484063792875365805228334946318259824257875286641) (6399210160585669517153022364754823823356422439003632828902069970996645674915055457341866363346119155) := rfl
  have hInt19 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6399210160585669517153022364754823823356422439003632828902069970996645674915055457341866363346119155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29453284020170003967354321785101524213866164964440743949620003295347314955551730169681440977657026016647637054808538913443755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2877891244299144837481 : Int) * (2133870656893116785316989178602068406858644339182860484063792875365805228334946318259824257875286641 : Int) * (29453284020170003967354321785101524213866164964440743949620003295347314955551730169681440977657026016647637054808538913443755 : Int) = (6141047679939565431194957054672848723288673525784694048545628493290794473772312201984943161326779898477795460588235391321 : Int) * 4602643651490010742569321 * 6399210160585669517153022364754823823356422439003632828902069970996645674915055457341866363346119155 := rfl
  have hBridge23 : ((q11EdgeS001G028082F01LogY ^ 2) * q11EdgeS001G028082F01LogH1) = N3.frac (6141047679939565431194957054672848723288673525784694048545628493290794473772312201984943161326779898477795460588235391321) (29453284020170003967354321785101524213866164964440743949620003295347314955551730169681440977657026016647637054808538913443755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29453284020170003967354321785101524213866164964440743949620003295347314955551730169681440977657026016647637054808538913443755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29453284020170003967354321785101524213866164964440743949620003295347314955551730169681440977657026016647637054808538913443755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29453284020170003967354321785101524213866164964440743949620003295347314955551730169681440977657026016647637054808538913443755 + (6141047679939565431194957054672848723288673525784694048545628493290794473772312201984943161326779898477795460588235391321 : Int) * 1) * (29453284020170003967354321785101524213866164964440743949620003295347314955551730169681440977657026016647637054808538913443755 : Int) = (29459425067849943532785516742156197062589453637966528643668548923840605750025502481883425920818352796546114850269127148835076 : Int) * 1 * 29453284020170003967354321785101524213866164964440743949620003295347314955551730169681440977657026016647637054808538913443755 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082F01LogY ^ 2) * q11EdgeS001G028082F01LogH1)) = N3.frac (29459425067849943532785516742156197062589453637966528643668548923840605750025502481883425920818352796546114850269127148835076) (29453284020170003967354321785101524213866164964440743949620003295347314955551730169681440977657026016647637054808538913443755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29453284020170003967354321785101524213866164964440743949620003295347314955551730169681440977657026016647637054808538913443755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29453284020170003967354321785101524213866164964440743949620003295347314955551730169681440977657026016647637054808538913443755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29459425067849943532785516742156197062589453637966528643668548923840605750025502481883425920818352796546114850269127148835076 : Int) * 29453284020170003967354321785101524213866164964440743949620003295347314955551730169681440977657026016647637054808538913443755 = (29459425067849943532785516742156197062589453637966528643668548923840605750025502481883425920818352796546114850269127148835076 : Int) * 29453284020170003967354321785101524213866164964440743949620003295347314955551730169681440977657026016647637054808538913443755 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082F01LogY ^ 2) * q11EdgeS001G028082F01LogH1)) = q11EdgeS001G028082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F01LogY ^ 2) 0 5 q11EdgeS001G028082F01LogH1 q11EdgeS001G028082F01LogH0 q11EdgeS001G028082F01LogH1_exact hBridge32
theorem q11EdgeS001G028082F01LogP0_exact : (q11EdgeS001G028082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G028082F01LogP0 := by
  have hBridge1 : q11EdgeS001G028082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G028082F01LogP1_exact : (q11EdgeS001G028082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G028082F01LogP1 := by
  have hBridge1 : q11EdgeS001G028082F01LogP1 = N3.frac (2877891244299144837481) (4602643651490010742569321) := rfl
  have hBridge2 : q11EdgeS001G028082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082F01LogY = N3.frac (-53645980691) (2145377274861) := rfl
  have hInt4 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53645980691 : Int) * (-53645980691 : Int) * (4602643651490010742569321 : Int) = (2877891244299144837481 : Int) * 2145377274861 * 2145377274861 := rfl
  have hBridge8 : (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) = N3.frac (2877891244299144837481) (4602643651490010742569321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F01LogY ^ 2) = (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) := pow_two q11EdgeS001G028082F01LogY
  have hBridge10 : (q11EdgeS001G028082F01LogY ^ 2) = N3.frac (2877891244299144837481) (4602643651490010742569321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2877891244299144837481 : Int) * (4602643651490010742569321 : Int) = (2877891244299144837481 : Int) * 1 * 4602643651490010742569321 := rfl
  have hBridge15 : (q11EdgeS001G028082F01LogP0 * (q11EdgeS001G028082F01LogY ^ 2)) = N3.frac (2877891244299144837481) (4602643651490010742569321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2877891244299144837481 : Int) * 4602643651490010742569321 = (2877891244299144837481 : Int) * 4602643651490010742569321 := rfl
  have hBridge19 : (q11EdgeS001G028082F01LogP0 * (q11EdgeS001G028082F01LogY ^ 2)) = q11EdgeS001G028082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F01LogY ^ 2) 0 q11EdgeS001G028082F01LogP0 q11EdgeS001G028082F01LogP1 q11EdgeS001G028082F01LogP0_exact hBridge19
theorem q11EdgeS001G028082F01LogP2_exact : (q11EdgeS001G028082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G028082F01LogP2 := by
  have hBridge1 : q11EdgeS001G028082F01LogP2 = N3.frac (8282258014013680153038233466519533902425361) (21184328582601299467657071983895279375616490401041) := rfl
  have hBridge2 : q11EdgeS001G028082F01LogP1 = N3.frac (2877891244299144837481) (4602643651490010742569321) := rfl
  have hBridge3 : q11EdgeS001G028082F01LogY = N3.frac (-53645980691) (2145377274861) := rfl
  have hInt4 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53645980691 : Int) * (-53645980691 : Int) * (4602643651490010742569321 : Int) = (2877891244299144837481 : Int) * 2145377274861 * 2145377274861 := rfl
  have hBridge8 : (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) = N3.frac (2877891244299144837481) (4602643651490010742569321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F01LogY ^ 2) = (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) := pow_two q11EdgeS001G028082F01LogY
  have hBridge10 : (q11EdgeS001G028082F01LogY ^ 2) = N3.frac (2877891244299144837481) (4602643651490010742569321) := hBridge9.trans hBridge8
  have hInt11 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21184328582601299467657071983895279375616490401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2877891244299144837481 : Int) * (2877891244299144837481 : Int) * (21184328582601299467657071983895279375616490401041 : Int) = (8282258014013680153038233466519533902425361 : Int) * 4602643651490010742569321 * 4602643651490010742569321 := rfl
  have hBridge15 : (q11EdgeS001G028082F01LogP1 * (q11EdgeS001G028082F01LogY ^ 2)) = N3.frac (8282258014013680153038233466519533902425361) (21184328582601299467657071983895279375616490401041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21184328582601299467657071983895279375616490401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21184328582601299467657071983895279375616490401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8282258014013680153038233466519533902425361 : Int) * 21184328582601299467657071983895279375616490401041 = (8282258014013680153038233466519533902425361 : Int) * 21184328582601299467657071983895279375616490401041 := rfl
  have hBridge19 : (q11EdgeS001G028082F01LogP1 * (q11EdgeS001G028082F01LogY ^ 2)) = q11EdgeS001G028082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F01LogY ^ 2) 1 q11EdgeS001G028082F01LogP1 q11EdgeS001G028082F01LogP2 q11EdgeS001G028082F01LogP1_exact hBridge19
theorem q11EdgeS001G028082F01LogP3_exact : (q11EdgeS001G028082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G028082F01LogP3 := by
  have hBridge1 : q11EdgeS001G028082F01LogP3 = N3.frac (23835437821556394136223144260415671331472418009391988328077755641) (97503915461788248638754456387211583125654413531340179958946333914033063161) := rfl
  have hBridge2 : q11EdgeS001G028082F01LogP2 = N3.frac (8282258014013680153038233466519533902425361) (21184328582601299467657071983895279375616490401041) := rfl
  have hBridge3 : q11EdgeS001G028082F01LogY = N3.frac (-53645980691) (2145377274861) := rfl
  have hInt4 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53645980691 : Int) * (-53645980691 : Int) * (4602643651490010742569321 : Int) = (2877891244299144837481 : Int) * 2145377274861 * 2145377274861 := rfl
  have hBridge8 : (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) = N3.frac (2877891244299144837481) (4602643651490010742569321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F01LogY ^ 2) = (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) := pow_two q11EdgeS001G028082F01LogY
  have hBridge10 : (q11EdgeS001G028082F01LogY ^ 2) = N3.frac (2877891244299144837481) (4602643651490010742569321) := hBridge9.trans hBridge8
  have hInt11 : (21184328582601299467657071983895279375616490401041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97503915461788248638754456387211583125654413531340179958946333914033063161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8282258014013680153038233466519533902425361 : Int) * (2877891244299144837481 : Int) * (97503915461788248638754456387211583125654413531340179958946333914033063161 : Int) = (23835437821556394136223144260415671331472418009391988328077755641 : Int) * 21184328582601299467657071983895279375616490401041 * 4602643651490010742569321 := rfl
  have hBridge15 : (q11EdgeS001G028082F01LogP2 * (q11EdgeS001G028082F01LogY ^ 2)) = N3.frac (23835437821556394136223144260415671331472418009391988328077755641) (97503915461788248638754456387211583125654413531340179958946333914033063161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97503915461788248638754456387211583125654413531340179958946333914033063161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97503915461788248638754456387211583125654413531340179958946333914033063161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23835437821556394136223144260415671331472418009391988328077755641 : Int) * 97503915461788248638754456387211583125654413531340179958946333914033063161 = (23835437821556394136223144260415671331472418009391988328077755641 : Int) * 97503915461788248638754456387211583125654413531340179958946333914033063161 := rfl
  have hBridge19 : (q11EdgeS001G028082F01LogP2 * (q11EdgeS001G028082F01LogY ^ 2)) = q11EdgeS001G028082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F01LogY ^ 2) 2 q11EdgeS001G028082F01LogP2 q11EdgeS001G028082F01LogP3 q11EdgeS001G028082F01LogP2_exact hBridge19
theorem q11EdgeS001G028082F01LogP4_exact : (q11EdgeS001G028082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G028082F01LogP4 := by
  have hBridge1 : q11EdgeS001G028082F01LogP4 = N3.frac (68595797810693829310267498299555970190159157358695940338978836190431776524358175980321) (448775777495618381722419750255533099300320534683371652935989322641323203175861032073325693013883681) := rfl
  have hBridge2 : q11EdgeS001G028082F01LogP3 = N3.frac (23835437821556394136223144260415671331472418009391988328077755641) (97503915461788248638754456387211583125654413531340179958946333914033063161) := rfl
  have hBridge3 : q11EdgeS001G028082F01LogY = N3.frac (-53645980691) (2145377274861) := rfl
  have hInt4 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53645980691 : Int) * (-53645980691 : Int) * (4602643651490010742569321 : Int) = (2877891244299144837481 : Int) * 2145377274861 * 2145377274861 := rfl
  have hBridge8 : (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) = N3.frac (2877891244299144837481) (4602643651490010742569321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F01LogY ^ 2) = (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) := pow_two q11EdgeS001G028082F01LogY
  have hBridge10 : (q11EdgeS001G028082F01LogY ^ 2) = N3.frac (2877891244299144837481) (4602643651490010742569321) := hBridge9.trans hBridge8
  have hInt11 : (97503915461788248638754456387211583125654413531340179958946333914033063161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (448775777495618381722419750255533099300320534683371652935989322641323203175861032073325693013883681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23835437821556394136223144260415671331472418009391988328077755641 : Int) * (2877891244299144837481 : Int) * (448775777495618381722419750255533099300320534683371652935989322641323203175861032073325693013883681 : Int) = (68595797810693829310267498299555970190159157358695940338978836190431776524358175980321 : Int) * 97503915461788248638754456387211583125654413531340179958946333914033063161 * 4602643651490010742569321 := rfl
  have hBridge15 : (q11EdgeS001G028082F01LogP3 * (q11EdgeS001G028082F01LogY ^ 2)) = N3.frac (68595797810693829310267498299555970190159157358695940338978836190431776524358175980321) (448775777495618381722419750255533099300320534683371652935989322641323203175861032073325693013883681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (448775777495618381722419750255533099300320534683371652935989322641323203175861032073325693013883681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (448775777495618381722419750255533099300320534683371652935989322641323203175861032073325693013883681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68595797810693829310267498299555970190159157358695940338978836190431776524358175980321 : Int) * 448775777495618381722419750255533099300320534683371652935989322641323203175861032073325693013883681 = (68595797810693829310267498299555970190159157358695940338978836190431776524358175980321 : Int) * 448775777495618381722419750255533099300320534683371652935989322641323203175861032073325693013883681 := rfl
  have hBridge19 : (q11EdgeS001G028082F01LogP3 * (q11EdgeS001G028082F01LogY ^ 2)) = q11EdgeS001G028082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F01LogY ^ 2) 3 q11EdgeS001G028082F01LogP3 q11EdgeS001G028082F01LogP4 q11EdgeS001G028082F01LogP3_exact hBridge19
theorem q11EdgeS001G028082F01LogP5_exact : (q11EdgeS001G028082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G028082F01LogP5 := by
  have hBridge1 : q11EdgeS001G028082F01LogP5 = N3.frac (197411245915110219724808933826946540801641168486007655753484586868552222240500382329174159800790723399211401) (2065554983232701576931342047266860139673731049454285939324000231102279230649082375536101055575947279089574546700858573150601) := rfl
  have hBridge2 : q11EdgeS001G028082F01LogP4 = N3.frac (68595797810693829310267498299555970190159157358695940338978836190431776524358175980321) (448775777495618381722419750255533099300320534683371652935989322641323203175861032073325693013883681) := rfl
  have hBridge3 : q11EdgeS001G028082F01LogY = N3.frac (-53645980691) (2145377274861) := rfl
  have hInt4 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53645980691 : Int) * (-53645980691 : Int) * (4602643651490010742569321 : Int) = (2877891244299144837481 : Int) * 2145377274861 * 2145377274861 := rfl
  have hBridge8 : (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) = N3.frac (2877891244299144837481) (4602643651490010742569321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F01LogY ^ 2) = (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) := pow_two q11EdgeS001G028082F01LogY
  have hBridge10 : (q11EdgeS001G028082F01LogY ^ 2) = N3.frac (2877891244299144837481) (4602643651490010742569321) := hBridge9.trans hBridge8
  have hInt11 : (448775777495618381722419750255533099300320534683371652935989322641323203175861032073325693013883681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2065554983232701576931342047266860139673731049454285939324000231102279230649082375536101055575947279089574546700858573150601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68595797810693829310267498299555970190159157358695940338978836190431776524358175980321 : Int) * (2877891244299144837481 : Int) * (2065554983232701576931342047266860139673731049454285939324000231102279230649082375536101055575947279089574546700858573150601 : Int) = (197411245915110219724808933826946540801641168486007655753484586868552222240500382329174159800790723399211401 : Int) * 448775777495618381722419750255533099300320534683371652935989322641323203175861032073325693013883681 * 4602643651490010742569321 := rfl
  have hBridge15 : (q11EdgeS001G028082F01LogP4 * (q11EdgeS001G028082F01LogY ^ 2)) = N3.frac (197411245915110219724808933826946540801641168486007655753484586868552222240500382329174159800790723399211401) (2065554983232701576931342047266860139673731049454285939324000231102279230649082375536101055575947279089574546700858573150601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2065554983232701576931342047266860139673731049454285939324000231102279230649082375536101055575947279089574546700858573150601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2065554983232701576931342047266860139673731049454285939324000231102279230649082375536101055575947279089574546700858573150601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (197411245915110219724808933826946540801641168486007655753484586868552222240500382329174159800790723399211401 : Int) * 2065554983232701576931342047266860139673731049454285939324000231102279230649082375536101055575947279089574546700858573150601 = (197411245915110219724808933826946540801641168486007655753484586868552222240500382329174159800790723399211401 : Int) * 2065554983232701576931342047266860139673731049454285939324000231102279230649082375536101055575947279089574546700858573150601 := rfl
  have hBridge19 : (q11EdgeS001G028082F01LogP4 * (q11EdgeS001G028082F01LogY ^ 2)) = q11EdgeS001G028082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F01LogY ^ 2) 4 q11EdgeS001G028082F01LogP4 q11EdgeS001G028082F01LogP5 q11EdgeS001G028082F01LogP4_exact hBridge19
theorem q11EdgeS001G028082F01LogP6_exact : (q11EdgeS001G028082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G028082F01LogP6 := by
  have hBridge1 : q11EdgeS001G028082F01LogP6 = N3.frac (568128096145281023717141092035325030082570665942392251814745214040861760680909593715678520809731575425568671729422362435707320881) (9507013530379549499792347023747877618691433220996100864398902478620122089488642064010159955068965645564697100305027096932289791453117777480615311921) := rfl
  have hBridge2 : q11EdgeS001G028082F01LogP5 = N3.frac (197411245915110219724808933826946540801641168486007655753484586868552222240500382329174159800790723399211401) (2065554983232701576931342047266860139673731049454285939324000231102279230649082375536101055575947279089574546700858573150601) := rfl
  have hBridge3 : q11EdgeS001G028082F01LogY = N3.frac (-53645980691) (2145377274861) := rfl
  have hInt4 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53645980691 : Int) * (-53645980691 : Int) * (4602643651490010742569321 : Int) = (2877891244299144837481 : Int) * 2145377274861 * 2145377274861 := rfl
  have hBridge8 : (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) = N3.frac (2877891244299144837481) (4602643651490010742569321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F01LogY ^ 2) = (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) := pow_two q11EdgeS001G028082F01LogY
  have hBridge10 : (q11EdgeS001G028082F01LogY ^ 2) = N3.frac (2877891244299144837481) (4602643651490010742569321) := hBridge9.trans hBridge8
  have hInt11 : (2065554983232701576931342047266860139673731049454285939324000231102279230649082375536101055575947279089574546700858573150601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9507013530379549499792347023747877618691433220996100864398902478620122089488642064010159955068965645564697100305027096932289791453117777480615311921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (197411245915110219724808933826946540801641168486007655753484586868552222240500382329174159800790723399211401 : Int) * (2877891244299144837481 : Int) * (9507013530379549499792347023747877618691433220996100864398902478620122089488642064010159955068965645564697100305027096932289791453117777480615311921 : Int) = (568128096145281023717141092035325030082570665942392251814745214040861760680909593715678520809731575425568671729422362435707320881 : Int) * 2065554983232701576931342047266860139673731049454285939324000231102279230649082375536101055575947279089574546700858573150601 * 4602643651490010742569321 := rfl
  have hBridge15 : (q11EdgeS001G028082F01LogP5 * (q11EdgeS001G028082F01LogY ^ 2)) = N3.frac (568128096145281023717141092035325030082570665942392251814745214040861760680909593715678520809731575425568671729422362435707320881) (9507013530379549499792347023747877618691433220996100864398902478620122089488642064010159955068965645564697100305027096932289791453117777480615311921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9507013530379549499792347023747877618691433220996100864398902478620122089488642064010159955068965645564697100305027096932289791453117777480615311921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9507013530379549499792347023747877618691433220996100864398902478620122089488642064010159955068965645564697100305027096932289791453117777480615311921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (568128096145281023717141092035325030082570665942392251814745214040861760680909593715678520809731575425568671729422362435707320881 : Int) * 9507013530379549499792347023747877618691433220996100864398902478620122089488642064010159955068965645564697100305027096932289791453117777480615311921 = (568128096145281023717141092035325030082570665942392251814745214040861760680909593715678520809731575425568671729422362435707320881 : Int) * 9507013530379549499792347023747877618691433220996100864398902478620122089488642064010159955068965645564697100305027096932289791453117777480615311921 := rfl
  have hBridge19 : (q11EdgeS001G028082F01LogP5 * (q11EdgeS001G028082F01LogY ^ 2)) = q11EdgeS001G028082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F01LogY ^ 2) 5 q11EdgeS001G028082F01LogP5 q11EdgeS001G028082F01LogP6 q11EdgeS001G028082F01LogP5_exact hBridge19
def q11EdgeS001G028082F01LogPositive : QI := ⟨((748373663801 : Rat) / 274877906944), ((1496747327603 : Rat) / 549755813888)⟩
theorem q11EdgeS001G028082F01LogPositive_exact : logPos q11EdgeS001G028082F01LogArgument q11EdgeS001G028082F01LogK = q11EdgeS001G028082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G028082F01LogArgument q11EdgeS001G028082F01LogK q11EdgeS001G028082F01LogDown q11EdgeS001G028082F01LogUp q11EdgeS001G028082F01LogY q11EdgeS001G028082F01LogH0 q11EdgeS001G028082F01LogP6 q11EdgeS001G028082F01LogPositive
    q11EdgeS001G028082F01LogDown_exact q11EdgeS001G028082F01LogUp_exact q11EdgeS001G028082F01LogY_exact q11EdgeS001G028082F01LogH0_exact q11EdgeS001G028082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F01LogDown = N3.frac (1045865647085) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G028082F01LogUp = N3.frac (522932823543) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G028082F01LogY = N3.frac (-53645980691) (2145377274861) := rfl
  have hBridge7 : q11EdgeS001G028082F01LogH0 = N3.frac (29459425067849943532785516742156197062589453637966528643668548923840605750025502481883425920818352796546114850269127148835076) (29453284020170003967354321785101524213866164964440743949620003295347314955551730169681440977657026016647637054808538913443755) := rfl
  have hBridge8 : q11EdgeS001G028082F01LogP6 = N3.frac (568128096145281023717141092035325030082570665942392251814745214040861760680909593715678520809731575425568671729422362435707320881) (9507013530379549499792347023747877618691433220996100864398902478620122089488642064010159955068965645564697100305027096932289791453117777480615311921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1045865647085 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1045865647084 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G028082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2145377274861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2145377274860 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-53645980691 : Int) * 1 < (0 : Int) * 2145377274861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53645980690 rfl
  have hBridge16 : q11EdgeS001G028082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G028082F01LogY) = N3.frac (53645980691) (2145377274861) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-53645980691) (2145377274861))
  have hInt18 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (29453284020170003967354321785101524213866164964440743949620003295347314955551730169681440977657026016647637054808538913443755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63188406206899361669418173279331992888161598340384958223551236546266062279855040214144766969133446064305285603520147310237037058698943055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-53645980691 : Int) * (29459425067849943532785516742156197062589453637966528643668548923840605750025502481883425920818352796546114850269127148835076 : Int) * (63188406206899361669418173279331992888161598340384958223551236546266062279855040214144766969133446064305285603520147310237037058698943055 : Int) = (-1580379748357839435645252156594168573325664748322592100122541394972341965627611678900690844261150249041938728748605951179830370239517516 : Int) * 2145377274861 * 29453284020170003967354321785101524213866164964440743949620003295347314955551730169681440977657026016647637054808538913443755 := rfl
  have hBridge22 : (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogH0) = N3.frac (-1580379748357839435645252156594168573325664748322592100122541394972341965627611678900690844261150249041938728748605951179830370239517516) (63188406206899361669418173279331992888161598340384958223551236546266062279855040214144766969133446064305285603520147310237037058698943055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (63188406206899361669418173279331992888161598340384958223551236546266062279855040214144766969133446064305285603520147310237037058698943055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63188406206899361669418173279331992888161598340384958223551236546266062279855040214144766969133446064305285603520147310237037058698943055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1580379748357839435645252156594168573325664748322592100122541394972341965627611678900690844261150249041938728748605951179830370239517516 : Int) * (63188406206899361669418173279331992888161598340384958223551236546266062279855040214144766969133446064305285603520147310237037058698943055 : Int) = (-3160759496715678871290504313188337146651329496645184200245082789944683931255223357801381688522300498083877457497211902359660740479035032 : Int) * 1 * 63188406206899361669418173279331992888161598340384958223551236546266062279855040214144766969133446064305285603520147310237037058698943055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogH0)) = N3.frac (-3160759496715678871290504313188337146651329496645184200245082789944683931255223357801381688522300498083877457497211902359660740479035032) (63188406206899361669418173279331992888161598340384958223551236546266062279855040214144766969133446064305285603520147310237037058698943055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9507013530379549499792347023747877618691433220996100864398902478620122089488642064010159955068965645564697100305027096932289791453117777480615311921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20396130779872332740869361143191445736320761080506978440370803892421335843986252084297571289822567719995619476519307805075357965824419826693435472142544466917981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53645980691 : Int) * (568128096145281023717141092035325030082570665942392251814745214040861760680909593715678520809731575425568671729422362435707320881 : Int) * (20396130779872332740869361143191445736320761080506978440370803892421335843986252084297571289822567719995619476519307805075357965824419826693435472142544466917981 : Int) = (30477788875824337329098464069049700453718580080788586059201831461520732098488339076787944871322301780173067071291109631809558664909467108771 : Int) * 2145377274861 * 9507013530379549499792347023747877618691433220996100864398902478620122089488642064010159955068965645564697100305027096932289791453117777480615311921 := rfl
  have hBridge32 : ((-q11EdgeS001G028082F01LogY) * q11EdgeS001G028082F01LogP6) = N3.frac (30477788875824337329098464069049700453718580080788586059201831461520732098488339076787944871322301780173067071291109631809558664909467108771) (20396130779872332740869361143191445736320761080506978440370803892421335843986252084297571289822567719995619476519307805075357965824419826693435472142544466917981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2145377274861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-53645980691 : Int) * (-53645980691 : Int) * (4602643651490010742569321 : Int) = (2877891244299144837481 : Int) * 2145377274861 * 2145377274861 := rfl
  have hBridge37 : (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) = N3.frac (2877891244299144837481) (4602643651490010742569321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G028082F01LogY ^ 2) = (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogY) := pow_two q11EdgeS001G028082F01LogY
  have hBridge39 : (q11EdgeS001G028082F01LogY ^ 2) = N3.frac (2877891244299144837481) (4602643651490010742569321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4602643651490010742569321 - (2877891244299144837481 : Int) * 1) * (4602643651490010742569321 : Int) = (4599765760245711597731840 : Int) * 1 * 4602643651490010742569321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G028082F01LogY ^ 2)) = N3.frac (4599765760245711597731840) (4602643651490010742569321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20396130779872332740869361143191445736320761080506978440370803892421335843986252084297571289822567719995619476519307805075357965824419826693435472142544466917981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4602643651490010742569321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20383377707804723800368679426760563148483162707972849823996408785904470664797609754784557002565015271429108414001684051246821855726815131940991665233629271818240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4599765760245711597731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (30477788875824337329098464069049700453718580080788586059201831461520732098488339076787944871322301780173067071291109631809558664909467108771 : Int) * 4602643651490010742569321 * (20383377707804723800368679426760563148483162707972849823996408785904470664797609754784557002565015271429108414001684051246821855726815131940991665233629271818240 : Int) = (30477788875824337329098464069049700453718580080788586059201831461520732098488339076787944871322301780173067071291109631809558664909467108771 : Int) * 20396130779872332740869361143191445736320761080506978440370803892421335843986252084297571289822567719995619476519307805075357965824419826693435472142544466917981 * (4599765760245711597731840 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G028082F01LogY) * q11EdgeS001G028082F01LogP6) / ((1 : Rat) - (q11EdgeS001G028082F01LogY ^ 2))) = N3.frac (30477788875824337329098464069049700453718580080788586059201831461520732098488339076787944871322301780173067071291109631809558664909467108771) (20383377707804723800368679426760563148483162707972849823996408785904470664797609754784557002565015271429108414001684051246821855726815131940991665233629271818240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20383377707804723800368679426760563148483162707972849823996408785904470664797609754784557002565015271429108414001684051246821855726815131940991665233629271818240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10191688853902361900184339713380281574241581353986424911998204392952235332398804877392278501282507635714554207000842025623410927863407565970495832616814635909120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (30477788875824337329098464069049700453718580080788586059201831461520732098488339076787944871322301780173067071291109631809558664909467108771 : Int) * (10191688853902361900184339713380281574241581353986424911998204392952235332398804877392278501282507635714554207000842025623410927863407565970495832616814635909120 : Int) = (30477788875824337329098464069049700453718580080788586059201831461520732098488339076787944871322301780173067071291109631809558664909467108771 : Int) * 1 * 20383377707804723800368679426760563148483162707972849823996408785904470664797609754784557002565015271429108414001684051246821855726815131940991665233629271818240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G028082F01LogY) * q11EdgeS001G028082F01LogP6) / ((1 : Rat) - (q11EdgeS001G028082F01LogY ^ 2)))) = N3.frac (30477788875824337329098464069049700453718580080788586059201831461520732098488339076787944871322301780173067071291109631809558664909467108771) (10191688853902361900184339713380281574241581353986424911998204392952235332398804877392278501282507635714554207000842025623410927863407565970495832616814635909120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G028082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G028082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G028082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G028082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((522932823543 : Int) * 1099511627776 - (1045865647085 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G028082F01LogUp - q11EdgeS001G028082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1045865647085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1045865647085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1045865647085 : Int) = (1 : Int) * 1099511627776 * (1045865647085 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G028082F01LogUp - q11EdgeS001G028082F01LogDown) / q11EdgeS001G028082F01LogDown) = N3.frac (1) (1045865647085) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (63188406206899361669418173279331992888161598340384958223551236546266062279855040214144766969133446064305285603520147310237037058698943055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10191688853902361900184339713380281574241581353986424911998204392952235332398804877392278501282507635714554207000842025623410927863407565970495832616814635909120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (112108577392925980902027736847183097316657394893850674031980248322474588656386853651315063514107583992860096277009262281857520206497483225675454158784960995000320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3160759496715678871290504313188337146651329496645184200245082789944683931255223357801381688522300498083877457497211902359660740479035032 : Int) * 10191688853902361900184339713380281574241581353986424911998204392952235332398804877392278501282507635714554207000842025623410927863407565970495832616814635909120 - (30477788875824337329098464069049700453718580080788586059201831461520732098488339076787944871322301780173067071291109631809558664909467108771 : Int) * 63188406206899361669418173279331992888161598340384958223551236546266062279855040214144766969133446064305285603520147310237037058698943055) * (112108577392925980902027736847183097316657394893850674031980248322474588656386853651315063514107583992860096277009262281857520206497483225675454158784960995000320 : Int) = (-5607804847897638280608731773666099737673219867135082904294433044140585296729221530759095583831295524358457138032544622485218425902089670958679807230915048898049 : Int) * 63188406206899361669418173279331992888161598340384958223551236546266062279855040214144766969133446064305285603520147310237037058698943055 * 10191688853902361900184339713380281574241581353986424911998204392952235332398804877392278501282507635714554207000842025623410927863407565970495832616814635909120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082F01LogY) * q11EdgeS001G028082F01LogP6) / ((1 : Rat) - (q11EdgeS001G028082F01LogY ^ 2))))) = N3.frac (-5607804847897638280608731773666099737673219867135082904294433044140585296729221530759095583831295524358457138032544622485218425902089670958679807230915048898049) (112108577392925980902027736847183097316657394893850674031980248322474588656386853651315063514107583992860096277009262281857520206497483225675454158784960995000320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G028082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (112108577392925980902027736847183097316657394893850674031980248322474588656386853651315063514107583992860096277009262281857520206497483225675454158784960995000320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10691507090847585764124654469221410495439280976662700083921456176993807664526639332896715499315985106740960719777036884485008259439228365485711494329925632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5607804847897638280608731773666099737673219867135082904294433044140585296729221530759095583831295524358457138032544622485218425902089670958679807230915048898049 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 112108577392925980902027736847183097316657394893850674031980248322474588656386853651315063514107583992860096277009262281857520206497483225675454158784960995000320) * (10691507090847585764124654469221410495439280976662700083921456176993807664526639332896715499315985106740960719777036884485008259439228365485711494329925632000000000000000000000 : Int) = (29108350038344825018846065024244187845573626251931522648739281547858822832036117536587639133988741931356231707739904692669281691833817434223227566606883466961974369128925465551 : Int) * 112108577392925980902027736847183097316657394893850674031980248322474588656386853651315063514107583992860096277009262281857520206497483225675454158784960995000320 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082F01LogY) * q11EdgeS001G028082F01LogP6) / ((1 : Rat) - (q11EdgeS001G028082F01LogY ^ 2))))) + ((q11EdgeS001G028082F01LogK : Rat) * L2.lo)) = N3.frac (29108350038344825018846065024244187845573626251931522648739281547858822832036117536587639133988741931356231707739904692669281691833817434223227566606883466961974369128925465551) (10691507090847585764124654469221410495439280976662700083921456176993807664526639332896715499315985106740960719777036884485008259439228365485711494329925632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (63188406206899361669418173279331992888161598340384958223551236546266062279855040214144766969133446064305285603520147310237037058698943055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10191688853902361900184339713380281574241581353986424911998204392952235332398804877392278501282507635714554207000842025623410927863407565970495832616814635909120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (112108577392925980902027736847183097316657394893850674031980248322474588656386853651315063514107583992860096277009262281857520206497483225675454158784960995000320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3160759496715678871290504313188337146651329496645184200245082789944683931255223357801381688522300498083877457497211902359660740479035032 : Int) * 10191688853902361900184339713380281574241581353986424911998204392952235332398804877392278501282507635714554207000842025623410927863407565970495832616814635909120 + (30477788875824337329098464069049700453718580080788586059201831461520732098488339076787944871322301780173067071291109631809558664909467108771 : Int) * 63188406206899361669418173279331992888161598340384958223551236546266062279855040214144766969133446064305285603520147310237037058698943055) * (112108577392925980902027736847183097316657394893850674031980248322474588656386853651315063514107583992860096277009262281857520206497483225675454158784960995000320 : Int) = (-5607804847897638279938220418397964316433053657615989494312624282363236403426781238605639477664552064669122350863453983321410950333685259058869516602906772505087 : Int) * 63188406206899361669418173279331992888161598340384958223551236546266062279855040214144766969133446064305285603520147310237037058698943055 * 10191688853902361900184339713380281574241581353986424911998204392952235332398804877392278501282507635714554207000842025623410927863407565970495832616814635909120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082F01LogY) * q11EdgeS001G028082F01LogP6) / ((1 : Rat) - (q11EdgeS001G028082F01LogY ^ 2))))) = N3.frac (-5607804847897638279938220418397964316433053657615989494312624282363236403426781238605639477664552064669122350863453983321410950333685259058869516602906772505087) (112108577392925980902027736847183097316657394893850674031980248322474588656386853651315063514107583992860096277009262281857520206497483225675454158784960995000320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (112108577392925980902027736847183097316657394893850674031980248322474588656386853651315063514107583992860096277009262281857520206497483225675454158784960995000320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1045865647085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (22421715478585196180405547369436619463331478978770134806396049664494917731277370730263012702821516798572019255401852456371504041299496645135090831756992199000064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5607804847897638279938220418397964316433053657615989494312624282363236403426781238605639477664552064669122350863453983321410950333685259058869516602906772505087 : Int) * 1045865647085 + (1 : Int) * 112108577392925980902027736847183097316657394893850674031980248322474588656386853651315063514107583992860096277009262281857520206497483225675454158784960995000320) * (22421715478585196180405547369436619463331478978770134806396049664494917731277370730263012702821516798572019255401852456371504041299496645135090831756992199000064 : Int) = (-1121560969558089227886407357819526034194813495170784543527587653393324428232250982592591339637851546494413143804475112729399568071689841726174367620505788009779 : Int) * 112108577392925980902027736847183097316657394893850674031980248322474588656386853651315063514107583992860096277009262281857520206497483225675454158784960995000320 * 1045865647085 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082F01LogY) * q11EdgeS001G028082F01LogP6) / ((1 : Rat) - (q11EdgeS001G028082F01LogY ^ 2))))) + ((q11EdgeS001G028082F01LogUp - q11EdgeS001G028082F01LogDown) / q11EdgeS001G028082F01LogDown)) = N3.frac (-1121560969558089227886407357819526034194813495170784543527587653393324428232250982592591339637851546494413143804475112729399568071689841726174367620505788009779) (22421715478585196180405547369436619463331478978770134806396049664494917731277370730263012702821516798572019255401852456371504041299496645135090831756992199000064) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G028082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (22421715478585196180405547369436619463331478978770134806396049664494917731277370730263012702821516798572019255401852456371504041299496645135090831756992199000064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10691507090847585764124654469221410495439280976662700083921456176993807664526639332896715499315985106740960719777036884485008259439228365485711494329925632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1121560969558089227886407357819526034194813495170784543527587653393324428232250982592591339637851546494413143804475112729399568071689841726174367620505788009779 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 22421715478585196180405547369436619463331478978770134806396049664494917731277370730263012702821516798572019255401852456371504041299496645135090831756992199000064) * (10691507090847585764124654469221410495439280976662700083921456176993807664526639332896715499315985106740960719777036884485008259439228365485711494329925632000000000000000000000 : Int) = (29108350038355047658084911735797777999297081999409043837086442302706288905234043830064319626415383892119366823655832521916724029885773373654917596700493853023819749591108449329 : Int) * 22421715478585196180405547369436619463331478978770134806396049664494917731277370730263012702821516798572019255401852456371504041299496645135090831756992199000064 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082F01LogY) * q11EdgeS001G028082F01LogP6) / ((1 : Rat) - (q11EdgeS001G028082F01LogY ^ 2))))) + ((q11EdgeS001G028082F01LogUp - q11EdgeS001G028082F01LogDown) / q11EdgeS001G028082F01LogDown)) + ((q11EdgeS001G028082F01LogK : Rat) * L2.hi)) = N3.frac (29108350038355047658084911735797777999297081999409043837086442302706288905234043830064319626415383892119366823655832521916724029885773373654917596700493853023819749591108449329) (10691507090847585764124654469221410495439280976662700083921456176993807664526639332896715499315985106740960719777036884485008259439228365485711494329925632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10691507090847585764124654469221410495439280976662700083921456176993807664526639332896715499315985106740960719777036884485008259439228365485711494329925632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2993494655204 : Int) * 10691507090847585764124654469221410495439280976662700083921456176993807664526639332896715499315985106740960719777036884485008259439228365485711494329925632000000000000000000000 ≤ (29108350038344825018846065024244187845573626251931522648739281547858822832036117536587639133988741931356231707739904692669281691833817434223227566606883466961974369128925465551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6195722163175428761484040814215094963688573275417206151340867529961121374216402523853073654745034305858214389662750723750719255322328200629571062900967167735521833758622744576 rfl
  have hInt115 : (29108350038344825018846065024244187845573626251931522648739281547858822832036117536587639133988741931356231707739904692669281691833817434223227566606883466961974369128925465551 : Int) * 1099511627776 < ((2993494655204 : Int)+1) * 10691507090847585764124654469221410495439280976662700083921456176993807664526639332896715499315985106740960719777036884485008259439228365485711494329925632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4495784927672157002640613655006315531750707701245493932580588647032686290310236809043641844570950800882746330114286160734289004116900164856140431428958464264478166241377255423 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082F01LogY) * q11EdgeS001G028082F01LogP6) / ((1 : Rat) - (q11EdgeS001G028082F01LogY ^ 2))))) + ((q11EdgeS001G028082F01LogK : Rat) * L2.lo))) = N3.frac (2993494655204) 1099511627776 := root129_rdn_cert (2993494655204 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10691507090847585764124654469221410495439280976662700083921456176993807664526639332896715499315985106740960719777036884485008259439228365485711494329925632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2993494655206 : Int)-1) * 10691507090847585764124654469221410495439280976662700083921456176993807664526639332896715499315985106740960719777036884485008259439228365485711494329925632000000000000000000000 < (29108350038355047658084911735797777999297081999409043837086442302706288905234043830064319626415383892119366823655832521916724029885773373654917596700493853023819749591108449329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6744125781999000470592042122236580729161420067871110617701716083754018477905021716038700703648063672865506371079220035471050821051869182039840804170438014136361537876004962303 rfl
  have hInt119 : (29108350038355047658084911735797777999297081999409043837086442302706288905234043830064319626415383892119366823655832521916724029885773373654917596700493853023819749591108449329 : Int) * 1099511627776 ≤ (2993494655206 : Int) * 10691507090847585764124654469221410495439280976662700083921456176993807664526639332896715499315985106740960719777036884485008259439228365485711494329925632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3947381308848585293532612346984829766277860908791589466219740093239789186621617616858014795667921433875454348697816849013957438387359183445870690159487617863638462123995037696 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082F01LogY) * q11EdgeS001G028082F01LogP6) / ((1 : Rat) - (q11EdgeS001G028082F01LogY ^ 2))))) + ((q11EdgeS001G028082F01LogUp - q11EdgeS001G028082F01LogDown) / q11EdgeS001G028082F01LogDown)) + ((q11EdgeS001G028082F01LogK : Rat) * L2.hi))) = N3.frac (2993494655206) 1099511627776 := root129_rup_cert (2993494655206 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G028082F01LogPositive.lo = N3.frac (748373663801) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G028082F01LogPositive.hi = N3.frac (1496747327603) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2993494655204 : Int) * 274877906944 = (748373663801 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082F01LogY) * q11EdgeS001G028082F01LogP6) / ((1 : Rat) - (q11EdgeS001G028082F01LogY ^ 2))))) + ((q11EdgeS001G028082F01LogK : Rat) * L2.lo))) = q11EdgeS001G028082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2993494655206 : Int) * 549755813888 = (1496747327603 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G028082F01LogY * q11EdgeS001G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082F01LogY) * q11EdgeS001G028082F01LogP6) / ((1 : Rat) - (q11EdgeS001G028082F01LogY ^ 2))))) + ((q11EdgeS001G028082F01LogUp - q11EdgeS001G028082F01LogDown) / q11EdgeS001G028082F01LogDown)) + ((q11EdgeS001G028082F01LogK : Rat) * L2.hi))) = q11EdgeS001G028082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G028082F01LogValue : QI := ⟨((748373663801 : Rat) / 274877906944), ((1496747327603 : Rat) / 549755813888)⟩
theorem q11EdgeS001G028082F01LogValue_exact : logI q11EdgeS001G028082F01LogArgument = q11EdgeS001G028082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G028082F01LogArgument q11EdgeS001G028082F01LogK q11EdgeS001G028082F01LogPositive q11EdgeS001G028082F01LogValue q11EdgeS001G028082F01LogK_exact q11EdgeS001G028082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F01LogArgument = N3.frac (382591008272432243662683307337921409998389561) (25138462063112790426880581496135014025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25138462063112790426880581496135014025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25138462063112790426880581496135014024999999 rfl
  have hInt7 : (0 : Int) * 25138462063112790426880581496135014025000000 < (382591008272432243662683307337921409998389561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382591008272432243662683307337921409998389560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G028082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082F01LogPositive.lo = N3.frac (748373663801) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G028082F01LogPositive.hi = N3.frac (1496747327603) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G028082F01LogValue.lo = N3.frac (748373663801) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G028082F01LogValue.hi = N3.frac (1496747327603) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (748373663801 : Int) * 274877906944 = (748373663801 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G028082F01LogPositive.lo = q11EdgeS001G028082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1496747327603 : Int) * 549755813888 = (1496747327603 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G028082F01LogPositive.hi = q11EdgeS001G028082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G028082F01AtanMagnitude : Rat := ((19550663802675740346581 : Rat) / 602123863650000000000)
def q11EdgeS001G028082F01AtanReduced : Rat := ((602123863650000000000 : Rat) / 19550663802675740346581)
def q11EdgeS001G028082F01AtanRatio : Rat := ((602123863650000000000 : Rat) / 19550663802675740346581)
def q11EdgeS001G028082F01AtanDown : Rat := ((16931450413 : Rat) / 549755813888)
def q11EdgeS001G028082F01AtanUp : Rat := ((33862900827 : Rat) / 1099511627776)
def q11EdgeS001G028082F01AtanIndex : Nat := 0
theorem q11EdgeS001G028082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G028082F01AtanArgument = q11EdgeS001G028082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G028082F01AtanArgument = N3.frac (19550663802675740346581) (602123863650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt5 : (0 : Int) * 602123863650000000000 ≤ (19550663802675740346581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19550663802675740346581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G028082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G028082F01AtanMagnitude = N3.frac (19550663802675740346581) (602123863650000000000) := rfl
  have hInt8 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19550663802675740346581 : Int) * 602123863650000000000 = (19550663802675740346581 : Int) * 602123863650000000000 := rfl
  have hBridge11 : q11EdgeS001G028082F01AtanArgument = q11EdgeS001G028082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G028082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G028082F01AtanMagnitude = q11EdgeS001G028082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G028082F01AtanMagnitude = N3.frac (19550663802675740346581) (602123863650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt5 : (1 : Int) * 602123863650000000000 < (19550663802675740346581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18948539939025740346580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G028082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19550663802675740346581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19550663802675740346581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 602123863650000000000 * (19550663802675740346581 : Int) = (602123863650000000000 : Int) * 1 * (19550663802675740346581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G028082F01AtanMagnitude) = N3.frac (602123863650000000000) (19550663802675740346581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G028082F01AtanReduced = N3.frac (602123863650000000000) (19550663802675740346581) := rfl
  have hInt14 : (19550663802675740346581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19550663802675740346581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (602123863650000000000 : Int) * 19550663802675740346581 = (602123863650000000000 : Int) * 19550663802675740346581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G028082F01AtanMagnitude) = q11EdgeS001G028082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G028082F01AtanIndex_exact : atIdx q11EdgeS001G028082F01AtanReduced = q11EdgeS001G028082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G028082F01AtanReduced = N3.frac (602123863650000000000) (19550663802675740346581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19550663802675740346581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19550663802675740346580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (602123863650000000000 : Int) * 8 < (1 : Int) * 19550663802675740346581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14733672893475740346580 rfl
  have hBridge13 : q11EdgeS001G028082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G028082F01AtanIndex]
theorem q11EdgeS001G028082F01AtanRatio_exact : (q11EdgeS001G028082F01AtanReduced - (q11EdgeS001G028082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G028082F01AtanReduced * ((q11EdgeS001G028082F01AtanIndex : Rat) / 4)) = q11EdgeS001G028082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G028082F01AtanReduced = N3.frac (602123863650000000000) (19550663802675740346581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G028082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G028082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G028082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G028082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19550663802675740346581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19550663802675740346581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((602123863650000000000 : Int) * 1 - (0 : Int) * 19550663802675740346581) * (19550663802675740346581 : Int) = (602123863650000000000 : Int) * 19550663802675740346581 * 1 := rfl
  have hBridge16 : (q11EdgeS001G028082F01AtanReduced - ((q11EdgeS001G028082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (602123863650000000000) (19550663802675740346581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19550663802675740346581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (602123863650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19550663802675740346581 * 1 := rfl
  have hBridge22 : (q11EdgeS001G028082F01AtanReduced * ((q11EdgeS001G028082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G028082F01AtanReduced * ((q11EdgeS001G028082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19550663802675740346581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19550663802675740346581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (602123863650000000000 : Int) * 1 * (19550663802675740346581 : Int) = (602123863650000000000 : Int) * 19550663802675740346581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082F01AtanReduced - ((q11EdgeS001G028082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082F01AtanReduced * ((q11EdgeS001G028082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (602123863650000000000) (19550663802675740346581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G028082F01AtanRatio = N3.frac (602123863650000000000) (19550663802675740346581) := rfl
  have hInt35 : (19550663802675740346581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19550663802675740346581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (602123863650000000000 : Int) * 19550663802675740346581 = (602123863650000000000 : Int) * 19550663802675740346581 := rfl
  have hBridge38 : ((q11EdgeS001G028082F01AtanReduced - ((q11EdgeS001G028082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082F01AtanReduced * ((q11EdgeS001G028082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G028082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G028082F01AtanDown_exact : rdn q11EdgeS001G028082F01AtanRatio = q11EdgeS001G028082F01AtanDown := by
  have hBridge1 : q11EdgeS001G028082F01AtanRatio = N3.frac (602123863650000000000) (19550663802675740346581) := rfl
  have hInt2 : 0 < (19550663802675740346581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (33862900826 : Int) * 19550663802675740346581 ≤ (602123863650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12109147950000728824094 rfl
  have hInt4 : (602123863650000000000 : Int) * 1099511627776 < ((33862900826 : Int)+1) * 19550663802675740346581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7441515852675011522486 rfl
  have hBridge5 : (rdn q11EdgeS001G028082F01AtanRatio) = N3.frac (33862900826) 1099511627776 := root129_rdn_cert (33862900826 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082F01AtanDown = N3.frac (16931450413) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33862900826 : Int) * 549755813888 = (16931450413 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G028082F01AtanRatio) = q11EdgeS001G028082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G028082F01AtanUp_exact : rup q11EdgeS001G028082F01AtanRatio = q11EdgeS001G028082F01AtanUp := by
  have hBridge1 : q11EdgeS001G028082F01AtanRatio = N3.frac (602123863650000000000) (19550663802675740346581) := rfl
  have hInt2 : 0 < (19550663802675740346581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((33862900827 : Int)-1) * 19550663802675740346581 < (602123863650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12109147950000728824093 rfl
  have hInt4 : (602123863650000000000 : Int) * 1099511627776 ≤ (33862900827 : Int) * 19550663802675740346581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7441515852675011522487 rfl
  have hBridge5 : (rup q11EdgeS001G028082F01AtanRatio) = N3.frac (33862900827) 1099511627776 := root129_rup_cert (33862900827 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082F01AtanUp = N3.frac (33862900827) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33862900827 : Int) * 1099511627776 = (33862900827 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G028082F01AtanRatio) = q11EdgeS001G028082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G028082F01AtanH0 : Rat := ((8735027795669246842752137327877843509202713424193501614266932905001247585834819153066953624996915898198834767510124853997 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G028082F01AtanH1 : Rat := ((9631491928591631226006736685507274838331732805390394426588823652278668856201351590976563467747227 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G028082F01AtanH2 : Rat := ((19118688403689385594707518276214579104348750516522372670565893956526065437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G028082F01AtanH3 : Rat := ((9036375131837804245187797789356365321866505804335 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G028082F01AtanH4 : Rat := ((3321965937822439329606863 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G028082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082F01AtanP1 : Rat := ((286674013087877870569 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G028082F01AtanP2 : Rat := ((82181989779908772627542166929741916383761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G028082F01AtanP3 : Rat := ((23559440813753412884023771238055804814084866147439169691430009 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G028082F01AtanP4 : Rat := ((6753879444185029954418036540711693860775560403705513424316561413600430999424505121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G028082F01AtanP5 : Rat := ((1936161724176248595192947336728195339939767925496146206689474939491571094322141925226162547510115683849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G028082F01AtanP6 : Rat := ((555047251456750073467386974509867949987066059506841131119047197226738865991339331753432828980901209585881375320499345740081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G028082F01AtanH6_exact : hsum (-q11EdgeS001G028082F01AtanDown ^ 2) 6 0 = q11EdgeS001G028082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G028082F01AtanDown = N3.frac (16931450413) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16931450413 : Int) * (16931450413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286674013087877870569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F01AtanDown ^ 2) = (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) := pow_two q11EdgeS001G028082F01AtanDown
  have hBridge8 : (q11EdgeS001G028082F01AtanDown ^ 2) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F01AtanDown ^ 2)) = N3.frac (-286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G028082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G028082F01AtanH5_exact : hsum (-q11EdgeS001G028082F01AtanDown ^ 2) 5 1 = q11EdgeS001G028082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G028082F01AtanDown = N3.frac (16931450413) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16931450413 : Int) * (16931450413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286674013087877870569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F01AtanDown ^ 2) = (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) := pow_two q11EdgeS001G028082F01AtanDown
  have hBridge8 : (q11EdgeS001G028082F01AtanDown ^ 2) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F01AtanDown ^ 2)) = N3.frac (-286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-286674013087877870569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F01AtanDown ^ 2)) * q11EdgeS001G028082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082F01AtanDown ^ 2)) * q11EdgeS001G028082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082F01AtanDown ^ 2)) * q11EdgeS001G028082F01AtanH6)) = q11EdgeS001G028082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F01AtanDown ^ 2) 5 0 q11EdgeS001G028082F01AtanH6 q11EdgeS001G028082F01AtanH5 q11EdgeS001G028082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cfe815cc195c7c1b : q11EdgeS001G028082F01AtanH4 = N3.frac (3321965937822439329606863) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G028082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F01AtanH4_exact : hsum (-q11EdgeS001G028082F01AtanDown ^ 2) 4 2 = q11EdgeS001G028082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G028082F01AtanDown = N3.frac (16931450413) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16931450413 : Int) * (16931450413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286674013087877870569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F01AtanDown ^ 2) = (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) := pow_two q11EdgeS001G028082F01AtanDown
  have hBridge8 : (q11EdgeS001G028082F01AtanDown ^ 2) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F01AtanDown ^ 2)) = N3.frac (-286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F01AtanH4 = N3.frac (3321965937822439329606863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cfe815cc195c7c1b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-286674013087877870569 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-286674013087877870569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F01AtanDown ^ 2)) * q11EdgeS001G028082F01AtanH5) = N3.frac (-286674013087877870569) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-286674013087877870569 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321965937822439329606863 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082F01AtanDown ^ 2)) * q11EdgeS001G028082F01AtanH5)) = N3.frac (3321965937822439329606863) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321965937822439329606863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321965937822439329606863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082F01AtanDown ^ 2)) * q11EdgeS001G028082F01AtanH5)) = q11EdgeS001G028082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F01AtanDown ^ 2) 4 1 q11EdgeS001G028082F01AtanH5 q11EdgeS001G028082F01AtanH4 q11EdgeS001G028082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a445ebbb9f4c693d : q11EdgeS001G028082F01AtanH3 = N3.frac (9036375131837804245187797789356365321866505804335) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G028082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F01AtanH3_exact : hsum (-q11EdgeS001G028082F01AtanDown ^ 2) 3 3 = q11EdgeS001G028082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G028082F01AtanDown = N3.frac (16931450413) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16931450413 : Int) * (16931450413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286674013087877870569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F01AtanDown ^ 2) = (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) := pow_two q11EdgeS001G028082F01AtanDown
  have hBridge8 : (q11EdgeS001G028082F01AtanDown ^ 2) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F01AtanDown ^ 2)) = N3.frac (-286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F01AtanH3 = N3.frac (9036375131837804245187797789356365321866505804335) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a445ebbb9f4c693d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F01AtanH4 = N3.frac (3321965937822439329606863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cfe815cc195c7c1b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-286674013087877870569 : Int) * (3321965937822439329606863 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-952321306736794456786016153662266036368115047 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F01AtanDown ^ 2)) * q11EdgeS001G028082F01AtanH4) = N3.frac (-952321306736794456786016153662266036368115047) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-952321306736794456786016153662266036368115047 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9036375131837804245187797789356365321866505804335 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082F01AtanDown ^ 2)) * q11EdgeS001G028082F01AtanH4)) = N3.frac (9036375131837804245187797789356365321866505804335) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9036375131837804245187797789356365321866505804335 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9036375131837804245187797789356365321866505804335 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082F01AtanDown ^ 2)) * q11EdgeS001G028082F01AtanH4)) = q11EdgeS001G028082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F01AtanDown ^ 2) 3 2 q11EdgeS001G028082F01AtanH4 q11EdgeS001G028082F01AtanH3 q11EdgeS001G028082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_57b2e86918135498 : q11EdgeS001G028082F01AtanH2 = N3.frac (19118688403689385594707518276214579104348750516522372670565893956526065437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G028082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F01AtanH2_exact : hsum (-q11EdgeS001G028082F01AtanDown ^ 2) 2 4 = q11EdgeS001G028082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G028082F01AtanDown = N3.frac (16931450413) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16931450413 : Int) * (16931450413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286674013087877870569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F01AtanDown ^ 2) = (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) := pow_two q11EdgeS001G028082F01AtanDown
  have hBridge8 : (q11EdgeS001G028082F01AtanDown ^ 2) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F01AtanDown ^ 2)) = N3.frac (-286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F01AtanH2 = N3.frac (19118688403689385594707518276214579104348750516522372670565893956526065437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_57b2e86918135498
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F01AtanH3 = N3.frac (9036375131837804245187797789356365321866505804335) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a445ebbb9f4c693d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-286674013087877870569 : Int) * (9036375131837804245187797789356365321866505804335 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2590493922811444812324994803467089969144710866787772068924638369116615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F01AtanDown ^ 2)) * q11EdgeS001G028082F01AtanH3) = N3.frac (-2590493922811444812324994803467089969144710866787772068924638369116615) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2590493922811444812324994803467089969144710866787772068924638369116615 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19118688403689385594707518276214579104348750516522372670565893956526065437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082F01AtanDown ^ 2)) * q11EdgeS001G028082F01AtanH3)) = N3.frac (19118688403689385594707518276214579104348750516522372670565893956526065437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19118688403689385594707518276214579104348750516522372670565893956526065437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19118688403689385594707518276214579104348750516522372670565893956526065437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082F01AtanDown ^ 2)) * q11EdgeS001G028082F01AtanH3)) = q11EdgeS001G028082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F01AtanDown ^ 2) 2 3 q11EdgeS001G028082F01AtanH3 q11EdgeS001G028082F01AtanH2 q11EdgeS001G028082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2437fd6bc833fca3 : q11EdgeS001G028082F01AtanH1 = N3.frac (9631491928591631226006736685507274838331732805390394426588823652278668856201351590976563467747227) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G028082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F01AtanH1_exact : hsum (-q11EdgeS001G028082F01AtanDown ^ 2) 1 5 = q11EdgeS001G028082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G028082F01AtanDown = N3.frac (16931450413) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16931450413 : Int) * (16931450413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286674013087877870569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F01AtanDown ^ 2) = (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) := pow_two q11EdgeS001G028082F01AtanDown
  have hBridge8 : (q11EdgeS001G028082F01AtanDown ^ 2) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F01AtanDown ^ 2)) = N3.frac (-286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F01AtanH1 = N3.frac (9631491928591631226006736685507274838331732805390394426588823652278668856201351590976563467747227) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2437fd6bc833fca3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F01AtanH2 = N3.frac (19118688403689385594707518276214579104348750516522372670565893956526065437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_57b2e86918135498
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-286674013087877870569 : Int) * (19118688403689385594707518276214579104348750516522372670565893956526065437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-5480831129662309798927652874884116223437988835910062820680476762986547223022765572347510423653 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F01AtanDown ^ 2)) * q11EdgeS001G028082F01AtanH2) = N3.frac (-5480831129662309798927652874884116223437988835910062820680476762986547223022765572347510423653) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-5480831129662309798927652874884116223437988835910062820680476762986547223022765572347510423653 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9631491928591631226006736685507274838331732805390394426588823652278668856201351590976563467747227 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082F01AtanDown ^ 2)) * q11EdgeS001G028082F01AtanH2)) = N3.frac (9631491928591631226006736685507274838331732805390394426588823652278668856201351590976563467747227) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9631491928591631226006736685507274838331732805390394426588823652278668856201351590976563467747227 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9631491928591631226006736685507274838331732805390394426588823652278668856201351590976563467747227 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082F01AtanDown ^ 2)) * q11EdgeS001G028082F01AtanH2)) = q11EdgeS001G028082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F01AtanDown ^ 2) 1 4 q11EdgeS001G028082F01AtanH2 q11EdgeS001G028082F01AtanH1 q11EdgeS001G028082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0cb8029a9746ccab : q11EdgeS001G028082F01AtanH0 = N3.frac (8735027795669246842752137327877843509202713424193501614266932905001247585834819153066953624996915898198834767510124853997) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G028082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F01AtanH0_exact : hsum (-q11EdgeS001G028082F01AtanDown ^ 2) 0 6 = q11EdgeS001G028082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G028082F01AtanDown = N3.frac (16931450413) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16931450413 : Int) * (16931450413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286674013087877870569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F01AtanDown ^ 2) = (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) := pow_two q11EdgeS001G028082F01AtanDown
  have hBridge8 : (q11EdgeS001G028082F01AtanDown ^ 2) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F01AtanDown ^ 2)) = N3.frac (-286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F01AtanH0 = N3.frac (8735027795669246842752137327877843509202713424193501614266932905001247585834819153066953624996915898198834767510124853997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0cb8029a9746ccab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F01AtanH1 = N3.frac (9631491928591631226006736685507274838331732805390394426588823652278668856201351590976563467747227) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2437fd6bc833fca3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-286674013087877870569 : Int) * (9631491928591631226006736685507274838331732805390394426588823652278668856201351590976563467747227 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2761098443192867362862604730004288211769556424915838817280640324283674212402272120274059686362994306443055620314662163 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F01AtanDown ^ 2)) * q11EdgeS001G028082F01AtanH1) = N3.frac (-2761098443192867362862604730004288211769556424915838817280640324283674212402272120274059686362994306443055620314662163) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2761098443192867362862604730004288211769556424915838817280640324283674212402272120274059686362994306443055620314662163 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735027795669246842752137327877843509202713424193501614266932905001247585834819153066953624996915898198834767510124853997 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082F01AtanDown ^ 2)) * q11EdgeS001G028082F01AtanH1)) = N3.frac (8735027795669246842752137327877843509202713424193501614266932905001247585834819153066953624996915898198834767510124853997) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735027795669246842752137327877843509202713424193501614266932905001247585834819153066953624996915898198834767510124853997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735027795669246842752137327877843509202713424193501614266932905001247585834819153066953624996915898198834767510124853997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082F01AtanDown ^ 2)) * q11EdgeS001G028082F01AtanH1)) = q11EdgeS001G028082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F01AtanDown ^ 2) 0 5 q11EdgeS001G028082F01AtanH1 q11EdgeS001G028082F01AtanH0 q11EdgeS001G028082F01AtanH1_exact hBridge33
theorem q11EdgeS001G028082F01AtanP0_exact : (q11EdgeS001G028082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G028082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G028082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cfdebc3dcf988813 : q11EdgeS001G028082F01AtanP1 = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G028082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F01AtanP1_exact : (q11EdgeS001G028082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G028082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G028082F01AtanP1 = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cfdebc3dcf988813
  have hBridge2 : q11EdgeS001G028082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082F01AtanDown = N3.frac (16931450413) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16931450413 : Int) * (16931450413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286674013087877870569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F01AtanDown ^ 2) = (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) := pow_two q11EdgeS001G028082F01AtanDown
  have hBridge10 : (q11EdgeS001G028082F01AtanDown ^ 2) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (286674013087877870569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286674013087877870569 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F01AtanP0 * (q11EdgeS001G028082F01AtanDown ^ 2)) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (286674013087877870569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (286674013087877870569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F01AtanP0 * (q11EdgeS001G028082F01AtanDown ^ 2)) = q11EdgeS001G028082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F01AtanDown ^ 2) 0 q11EdgeS001G028082F01AtanP0 q11EdgeS001G028082F01AtanP1 q11EdgeS001G028082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7cf358e8b20ea811 : q11EdgeS001G028082F01AtanP2 = N3.frac (82181989779908772627542166929741916383761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G028082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F01AtanP2_exact : (q11EdgeS001G028082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G028082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G028082F01AtanP2 = N3.frac (82181989779908772627542166929741916383761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7cf358e8b20ea811
  have hBridge2 : q11EdgeS001G028082F01AtanP1 = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cfdebc3dcf988813
  have hBridge3 : q11EdgeS001G028082F01AtanDown = N3.frac (16931450413) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16931450413 : Int) * (16931450413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286674013087877870569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F01AtanDown ^ 2) = (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) := pow_two q11EdgeS001G028082F01AtanDown
  have hBridge10 : (q11EdgeS001G028082F01AtanDown ^ 2) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (286674013087877870569 : Int) * (286674013087877870569 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (82181989779908772627542166929741916383761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F01AtanP1 * (q11EdgeS001G028082F01AtanDown ^ 2)) = N3.frac (82181989779908772627542166929741916383761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82181989779908772627542166929741916383761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (82181989779908772627542166929741916383761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F01AtanP1 * (q11EdgeS001G028082F01AtanDown ^ 2)) = q11EdgeS001G028082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F01AtanDown ^ 2) 1 q11EdgeS001G028082F01AtanP1 q11EdgeS001G028082F01AtanP2 q11EdgeS001G028082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2bbe543f72010f3a : q11EdgeS001G028082F01AtanP3 = N3.frac (23559440813753412884023771238055804814084866147439169691430009) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G028082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F01AtanP3_exact : (q11EdgeS001G028082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G028082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G028082F01AtanP3 = N3.frac (23559440813753412884023771238055804814084866147439169691430009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2bbe543f72010f3a
  have hBridge2 : q11EdgeS001G028082F01AtanP2 = N3.frac (82181989779908772627542166929741916383761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7cf358e8b20ea811
  have hBridge3 : q11EdgeS001G028082F01AtanDown = N3.frac (16931450413) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16931450413 : Int) * (16931450413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286674013087877870569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F01AtanDown ^ 2) = (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) := pow_two q11EdgeS001G028082F01AtanDown
  have hBridge10 : (q11EdgeS001G028082F01AtanDown ^ 2) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82181989779908772627542166929741916383761 : Int) * (286674013087877870569 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (23559440813753412884023771238055804814084866147439169691430009 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F01AtanP2 * (q11EdgeS001G028082F01AtanDown ^ 2)) = N3.frac (23559440813753412884023771238055804814084866147439169691430009) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23559440813753412884023771238055804814084866147439169691430009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (23559440813753412884023771238055804814084866147439169691430009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F01AtanP2 * (q11EdgeS001G028082F01AtanDown ^ 2)) = q11EdgeS001G028082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F01AtanDown ^ 2) 2 q11EdgeS001G028082F01AtanP2 q11EdgeS001G028082F01AtanP3 q11EdgeS001G028082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5344532f90d8beed : q11EdgeS001G028082F01AtanP4 = N3.frac (6753879444185029954418036540711693860775560403705513424316561413600430999424505121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G028082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F01AtanP4_exact : (q11EdgeS001G028082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G028082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G028082F01AtanP4 = N3.frac (6753879444185029954418036540711693860775560403705513424316561413600430999424505121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5344532f90d8beed
  have hBridge2 : q11EdgeS001G028082F01AtanP3 = N3.frac (23559440813753412884023771238055804814084866147439169691430009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2bbe543f72010f3a
  have hBridge3 : q11EdgeS001G028082F01AtanDown = N3.frac (16931450413) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16931450413 : Int) * (16931450413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286674013087877870569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F01AtanDown ^ 2) = (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) := pow_two q11EdgeS001G028082F01AtanDown
  have hBridge10 : (q11EdgeS001G028082F01AtanDown ^ 2) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23559440813753412884023771238055804814084866147439169691430009 : Int) * (286674013087877870569 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (6753879444185029954418036540711693860775560403705513424316561413600430999424505121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F01AtanP3 * (q11EdgeS001G028082F01AtanDown ^ 2)) = N3.frac (6753879444185029954418036540711693860775560403705513424316561413600430999424505121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6753879444185029954418036540711693860775560403705513424316561413600430999424505121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (6753879444185029954418036540711693860775560403705513424316561413600430999424505121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F01AtanP3 * (q11EdgeS001G028082F01AtanDown ^ 2)) = q11EdgeS001G028082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F01AtanDown ^ 2) 3 q11EdgeS001G028082F01AtanP3 q11EdgeS001G028082F01AtanP4 q11EdgeS001G028082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6d10a165873b37e7 : q11EdgeS001G028082F01AtanP5 = N3.frac (1936161724176248595192947336728195339939767925496146206689474939491571094322141925226162547510115683849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G028082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F01AtanP5_exact : (q11EdgeS001G028082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G028082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G028082F01AtanP5 = N3.frac (1936161724176248595192947336728195339939767925496146206689474939491571094322141925226162547510115683849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6d10a165873b37e7
  have hBridge2 : q11EdgeS001G028082F01AtanP4 = N3.frac (6753879444185029954418036540711693860775560403705513424316561413600430999424505121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5344532f90d8beed
  have hBridge3 : q11EdgeS001G028082F01AtanDown = N3.frac (16931450413) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16931450413 : Int) * (16931450413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286674013087877870569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F01AtanDown ^ 2) = (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) := pow_two q11EdgeS001G028082F01AtanDown
  have hBridge10 : (q11EdgeS001G028082F01AtanDown ^ 2) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6753879444185029954418036540711693860775560403705513424316561413600430999424505121 : Int) * (286674013087877870569 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1936161724176248595192947336728195339939767925496146206689474939491571094322141925226162547510115683849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F01AtanP4 * (q11EdgeS001G028082F01AtanDown ^ 2)) = N3.frac (1936161724176248595192947336728195339939767925496146206689474939491571094322141925226162547510115683849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1936161724176248595192947336728195339939767925496146206689474939491571094322141925226162547510115683849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1936161724176248595192947336728195339939767925496146206689474939491571094322141925226162547510115683849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F01AtanP4 * (q11EdgeS001G028082F01AtanDown ^ 2)) = q11EdgeS001G028082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F01AtanDown ^ 2) 4 q11EdgeS001G028082F01AtanP4 q11EdgeS001G028082F01AtanP5 q11EdgeS001G028082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3e1e7023c964c6a3 : q11EdgeS001G028082F01AtanP6 = N3.frac (555047251456750073467386974509867949987066059506841131119047197226738865991339331753432828980901209585881375320499345740081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G028082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F01AtanP6_exact : (q11EdgeS001G028082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G028082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G028082F01AtanP6 = N3.frac (555047251456750073467386974509867949987066059506841131119047197226738865991339331753432828980901209585881375320499345740081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3e1e7023c964c6a3
  have hBridge2 : q11EdgeS001G028082F01AtanP5 = N3.frac (1936161724176248595192947336728195339939767925496146206689474939491571094322141925226162547510115683849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6d10a165873b37e7
  have hBridge3 : q11EdgeS001G028082F01AtanDown = N3.frac (16931450413) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16931450413 : Int) * (16931450413 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (286674013087877870569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F01AtanDown ^ 2) = (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanDown) := pow_two q11EdgeS001G028082F01AtanDown
  have hBridge10 : (q11EdgeS001G028082F01AtanDown ^ 2) = N3.frac (286674013087877870569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1936161724176248595192947336728195339939767925496146206689474939491571094322141925226162547510115683849 : Int) * (286674013087877870569 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (555047251456750073467386974509867949987066059506841131119047197226738865991339331753432828980901209585881375320499345740081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F01AtanP5 * (q11EdgeS001G028082F01AtanDown ^ 2)) = N3.frac (555047251456750073467386974509867949987066059506841131119047197226738865991339331753432828980901209585881375320499345740081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (555047251456750073467386974509867949987066059506841131119047197226738865991339331753432828980901209585881375320499345740081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (555047251456750073467386974509867949987066059506841131119047197226738865991339331753432828980901209585881375320499345740081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F01AtanP5 * (q11EdgeS001G028082F01AtanDown ^ 2)) = q11EdgeS001G028082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F01AtanDown ^ 2) 5 q11EdgeS001G028082F01AtanP5 q11EdgeS001G028082F01AtanP6 q11EdgeS001G028082F01AtanP5_exact hBridge19
def q11EdgeS001G028082F01AtanSeries : QI := ⟨((581087413239482290235683783620336866179430074998922161257082542626321682529551810621609696393282967788081881639330125851662440275030859197583277012628785147 : Rat) / (45045 * 2 ^ 507)), ((581087413256647715526516264699675403150122884687164826349081984334139006097692410196178997309789220994807368391180222449454610178050149694682028257541896197 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G028082F01AtanShifted : QI := ⟨((581087413239482290235683783620336866179430074998922161257082542626321682529551810621609696393282967788081881639330125851662440275030859197583277012628785147 : Rat) / (45045 * 2 ^ 507)), ((581087413256647715526516264699675403150122884687164826349081984334139006097692410196178997309789220994807368391180222449454610178050149694682028257541896197 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G028082F01AtanPositive : QI := ⟨((554379844649749533745553657130585377153769514410890601496644580722938746476339830496651394190713245180285243394586024063027167999466074608352867124082283636220182366507471 : Rat) / (859165191650390625 * 2 ^ 507)), ((554379844650076938251954726852498807018899539374653765168737448992378131504629558847617640278861311415151277017127358641798065901809746297809983702955405505674676794306097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G028082F01AtanValue : QI := ⟨((846628312931 : Rat) / 549755813888), ((211657078233 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_e0efc59cc10165c9 : q11EdgeS001G028082F01AtanSeries.lo = N3.frac (581087413239482290235683783620336866179430074998922161257082542626321682529551810621609696393282967788081881639330125851662440275030859197583277012628785147) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G028082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76d04fd7151164c5 : q11EdgeS001G028082F01AtanSeries.hi = N3.frac (581087413256647715526516264699675403150122884687164826349081984334139006097692410196178997309789220994807368391180222449454610178050149694682028257541896197) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G028082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F01AtanSeries_exact : atser q11EdgeS001G028082F01AtanRatio = q11EdgeS001G028082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G028082F01AtanRatio q11EdgeS001G028082F01AtanDown q11EdgeS001G028082F01AtanUp q11EdgeS001G028082F01AtanH0 q11EdgeS001G028082F01AtanP6 q11EdgeS001G028082F01AtanSeries
    q11EdgeS001G028082F01AtanDown_exact q11EdgeS001G028082F01AtanUp_exact q11EdgeS001G028082F01AtanH0_exact q11EdgeS001G028082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F01AtanDown = N3.frac (16931450413) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G028082F01AtanUp = N3.frac (33862900827) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G028082F01AtanH0 = N3.frac (8735027795669246842752137327877843509202713424193501614266932905001247585834819153066953624996915898198834767510124853997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0cb8029a9746ccab
  have hBridge7 : q11EdgeS001G028082F01AtanP6 = N3.frac (555047251456750073467386974509867949987066059506841131119047197226738865991339331753432828980901209585881375320499345740081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3e1e7023c964c6a3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (16931450413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16931450413 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G028082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (16931450413 : Int) * (8735027795669246842752137327877843509202713424193501614266932905001247585834819153066953624996915898198834767510124853997 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (147896689978550549067114621616730029897439651506781707098796027826626663202698201698975782170605878808284926880478062440889070350761 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanH0) = N3.frac (147896689978550549067114621616730029897439651506781707098796027826626663202698201698975782170605878808284926880478062440889070350761) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16931450413 : Int) * (555047251456750073467386974509867949987066059506841131119047197226738865991339331753432828980901209585881375320499345740081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (9397755014911905883047169531595924174383972977895387845810978819651160227232213983039804286416438154155070771139276654797124238103453 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanP6) = N3.frac (9397755014911905883047169531595924174383972977895387845810978819651160227232213983039804286416438154155070771139276654797124238103453) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9397755014911905883047169531595924174383972977895387845810978819651160227232213983039804286416438154155070771139276654797124238103453 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (9397755014911905883047169531595924174383972977895387845810978819651160227232213983039804286416438154155070771139276654797124238103453 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanP6) / (13 : Rat)) = N3.frac (9397755014911905883047169531595924174383972977895387845810978819651160227232213983039804286416438154155070771139276654797124238103453) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((147896689978550549067114621616730029897439651506781707098796027826626663202698201698975782170605878808284926880478062440889070350761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (9397755014911905883047169531595924174383972977895387845810978819651160227232213983039804286416438154155070771139276654797124238103453 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (581087413239482290235683783620336866179430074998922161257082542626321682529551810621609696393282967788081881639330125851662440275030859197583277012628785147 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanH0) - ((q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanP6) / (13 : Rat))) = N3.frac (581087413239482290235683783620336866179430074998922161257082542626321682529551810621609696393282967788081881639330125851662440275030859197583277012628785147) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((147896689978550549067114621616730029897439651506781707098796027826626663202698201698975782170605878808284926880478062440889070350761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (9397755014911905883047169531595924174383972977895387845810978819651160227232213983039804286416438154155070771139276654797124238103453 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (581087413239482290300810225873676373948946959852881915785563475363136720301021893841792236768002210690547725344196042259957080719026046415327347982685714437 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanH0) + ((q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanP6) / (13 : Rat))) = N3.frac (581087413239482290300810225873676373948946959852881915785563475363136720301021893841792236768002210690547725344196042259957080719026046415327347982685714437) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33862900827 : Int) * 549755813888 - (16931450413 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G028082F01AtanUp - q11EdgeS001G028082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((581087413239482290300810225873676373948946959852881915785563475363136720301021893841792236768002210690547725344196042259957080719026046415327347982685714437 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (581087413256647715526516264699675403150122884687164826349081984334139006097692410196178997309789220994807368391180222449454610178050149694682028257541896197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanH0) + ((q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G028082F01AtanUp - q11EdgeS001G028082F01AtanDown)) = N3.frac (581087413256647715526516264699675403150122884687164826349081984334139006097692410196178997309789220994807368391180222449454610178050149694682028257541896197) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G028082F01AtanSeries.lo = N3.frac (581087413239482290235683783620336866179430074998922161257082542626321682529551810621609696393282967788081881639330125851662440275030859197583277012628785147) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0efc59cc10165c9
  have hBridge52 : q11EdgeS001G028082F01AtanSeries.hi = N3.frac (581087413256647715526516264699675403150122884687164826349081984334139006097692410196178997309789220994807368391180222449454610178050149694682028257541896197) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76d04fd7151164c5
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (581087413239482290235683783620336866179430074998922161257082542626321682529551810621609696393282967788081881639330125851662440275030859197583277012628785147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (581087413239482290235683783620336866179430074998922161257082542626321682529551810621609696393282967788081881639330125851662440275030859197583277012628785147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanH0) - ((q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanP6) / (13 : Rat))) = q11EdgeS001G028082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (581087413256647715526516264699675403150122884687164826349081984334139006097692410196178997309789220994807368391180222449454610178050149694682028257541896197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (581087413256647715526516264699675403150122884687164826349081984334139006097692410196178997309789220994807368391180222449454610178050149694682028257541896197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanH0) + ((q11EdgeS001G028082F01AtanDown * q11EdgeS001G028082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G028082F01AtanUp - q11EdgeS001G028082F01AtanDown)) = q11EdgeS001G028082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_444ea1fb6aef12b0 : q11EdgeS001G028082F01AtanShifted.lo = N3.frac (581087413239482290235683783620336866179430074998922161257082542626321682529551810621609696393282967788081881639330125851662440275030859197583277012628785147) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G028082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1db124774d6bca95 : q11EdgeS001G028082F01AtanShifted.hi = N3.frac (581087413256647715526516264699675403150122884687164826349081984334139006097692410196178997309789220994807368391180222449454610178050149694682028257541896197) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G028082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F01AtanShifted_exact : atanS q11EdgeS001G028082F01AtanReduced = q11EdgeS001G028082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G028082F01AtanReduced q11EdgeS001G028082F01AtanRatio q11EdgeS001G028082F01AtanIndex q11EdgeS001G028082F01AtanSeries q11EdgeS001G028082F01AtanShifted
    q11EdgeS001G028082F01AtanIndex_exact q11EdgeS001G028082F01AtanRatio_exact q11EdgeS001G028082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F01AtanSeries.lo = N3.frac (581087413239482290235683783620336866179430074998922161257082542626321682529551810621609696393282967788081881639330125851662440275030859197583277012628785147) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0efc59cc10165c9
  have hBridge5 : q11EdgeS001G028082F01AtanSeries.hi = N3.frac (581087413256647715526516264699675403150122884687164826349081984334139006097692410196178997309789220994807368391180222449454610178050149694682028257541896197) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76d04fd7151164c5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (581087413239482290235683783620336866179430074998922161257082542626321682529551810621609696393282967788081881639330125851662440275030859197583277012628785147 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (581087413239482290235683783620336866179430074998922161257082542626321682529551810621609696393282967788081881639330125851662440275030859197583277012628785147 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G028082F01AtanSeries.lo) = N3.frac (581087413239482290235683783620336866179430074998922161257082542626321682529551810621609696393282967788081881639330125851662440275030859197583277012628785147) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (581087413256647715526516264699675403150122884687164826349081984334139006097692410196178997309789220994807368391180222449454610178050149694682028257541896197 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (581087413256647715526516264699675403150122884687164826349081984334139006097692410196178997309789220994807368391180222449454610178050149694682028257541896197 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G028082F01AtanSeries.hi) = N3.frac (581087413256647715526516264699675403150122884687164826349081984334139006097692410196178997309789220994807368391180222449454610178050149694682028257541896197) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G028082F01AtanShifted.lo = N3.frac (581087413239482290235683783620336866179430074998922161257082542626321682529551810621609696393282967788081881639330125851662440275030859197583277012628785147) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_444ea1fb6aef12b0
  have hBridge17 : q11EdgeS001G028082F01AtanShifted.hi = N3.frac (581087413256647715526516264699675403150122884687164826349081984334139006097692410196178997309789220994807368391180222449454610178050149694682028257541896197) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1db124774d6bca95
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (581087413239482290235683783620336866179430074998922161257082542626321682529551810621609696393282967788081881639330125851662440275030859197583277012628785147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (581087413239482290235683783620336866179430074998922161257082542626321682529551810621609696393282967788081881639330125851662440275030859197583277012628785147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G028082F01AtanSeries.lo) = q11EdgeS001G028082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (581087413256647715526516264699675403150122884687164826349081984334139006097692410196178997309789220994807368391180222449454610178050149694682028257541896197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (581087413256647715526516264699675403150122884687164826349081984334139006097692410196178997309789220994807368391180222449454610178050149694682028257541896197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G028082F01AtanSeries.hi) = q11EdgeS001G028082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G028082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_baef6e7a5083016d : q11EdgeS001G028082F01AtanPositive.lo = N3.frac (554379844649749533745553657130585377153769514410890601496644580722938746476339830496651394190713245180285243394586024063027167999466074608352867124082283636220182366507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G028082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55eba3ad120c58b8 : q11EdgeS001G028082F01AtanPositive.hi = N3.frac (554379844650076938251954726852498807018899539374653765168737448992378131504629558847617640278861311415151277017127358641798065901809746297809983702955405505674676794306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G028082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F01AtanPositive_exact : atanP q11EdgeS001G028082F01AtanMagnitude = q11EdgeS001G028082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G028082F01AtanMagnitude q11EdgeS001G028082F01AtanReduced q11EdgeS001G028082F01AtanShifted q11EdgeS001G028082F01AtanPositive
    q11EdgeS001G028082F01AtanReduced_exact q11EdgeS001G028082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F01AtanMagnitude = N3.frac (19550663802675740346581) (602123863650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt7 : (1 : Int) * 602123863650000000000 < (19550663802675740346581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18948539939025740346580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G028082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G028082F01AtanShifted.lo = N3.frac (581087413239482290235683783620336866179430074998922161257082542626321682529551810621609696393282967788081881639330125851662440275030859197583277012628785147) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_444ea1fb6aef12b0
  have hBridge24 : q11EdgeS001G028082F01AtanShifted.hi = N3.frac (581087413256647715526516264699675403150122884687164826349081984334139006097692410196178997309789220994807368391180222449454610178050149694682028257541896197) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1db124774d6bca95
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (581087413256647715526516264699675403150122884687164826349081984334139006097692410196178997309789220994807368391180222449454610178050149694682028257541896197 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (554379844649749533745553657130585377153769514410890601496644580722938746476339830496651394190713245180285243394586024063027167999466074608352867124082283636220182366507471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082F01AtanShifted.hi) = N3.frac (554379844649749533745553657130585377153769514410890601496644580722938746476339830496651394190713245180285243394586024063027167999466074608352867124082283636220182366507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (581087413239482290235683783620336866179430074998922161257082542626321682529551810621609696393282967788081881639330125851662440275030859197583277012628785147 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (554379844650076938251954726852498807018899539374653765168737448992378131504629558847617640278861311415151277017127358641798065901809746297809983702955405505674676794306097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082F01AtanShifted.lo) = N3.frac (554379844650076938251954726852498807018899539374653765168737448992378131504629558847617640278861311415151277017127358641798065901809746297809983702955405505674676794306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G028082F01AtanPositive.lo = N3.frac (554379844649749533745553657130585377153769514410890601496644580722938746476339830496651394190713245180285243394586024063027167999466074608352867124082283636220182366507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_baef6e7a5083016d
  have hBridge46 : q11EdgeS001G028082F01AtanPositive.hi = N3.frac (554379844650076938251954726852498807018899539374653765168737448992378131504629558847617640278861311415151277017127358641798065901809746297809983702955405505674676794306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_55eba3ad120c58b8
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (554379844649749533745553657130585377153769514410890601496644580722938746476339830496651394190713245180285243394586024063027167999466074608352867124082283636220182366507471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (554379844649749533745553657130585377153769514410890601496644580722938746476339830496651394190713245180285243394586024063027167999466074608352867124082283636220182366507471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082F01AtanShifted.hi) = q11EdgeS001G028082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (554379844650076938251954726852498807018899539374653765168737448992378131504629558847617640278861311415151277017127358641798065901809746297809983702955405505674676794306097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (554379844650076938251954726852498807018899539374653765168737448992378131504629558847617640278861311415151277017127358641798065901809746297809983702955405505674676794306097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082F01AtanShifted.lo) = q11EdgeS001G028082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G028082F01AtanValue_exact : atanI q11EdgeS001G028082F01AtanArgument = q11EdgeS001G028082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G028082F01AtanArgument q11EdgeS001G028082F01AtanMagnitude q11EdgeS001G028082F01AtanPositive q11EdgeS001G028082F01AtanValue
    q11EdgeS001G028082F01AtanMagnitude_exact q11EdgeS001G028082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F01AtanArgument = N3.frac (19550663802675740346581) (602123863650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt7 : (0 : Int) * 602123863650000000000 ≤ (19550663802675740346581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19550663802675740346581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G028082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082F01AtanPositive.lo = N3.frac (554379844649749533745553657130585377153769514410890601496644580722938746476339830496651394190713245180285243394586024063027167999466074608352867124082283636220182366507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_baef6e7a5083016d
  have hBridge10 : q11EdgeS001G028082F01AtanPositive.hi = N3.frac (554379844650076938251954726852498807018899539374653765168737448992378131504629558847617640278861311415151277017127358641798065901809746297809983702955405505674676794306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_55eba3ad120c58b8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1693256625862 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (554379844649749533745553657130585377153769514410890601496644580722938746476339830496651394190713245180285243394586024063027167999466074608352867124082283636220182366507471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 153538069008475435770135113196392394965828485204333726470469536553589968564482046055046650426604363715942545852506664706334900158479007741830605028158545742201263275114496 rfl
  have hInt13 : (554379844649749533745553657130585377153769514410890601496644580722938746476339830496651394190713245180285243394586024063027167999466074608352867124082283636220182366507471 : Int) * 1099511627776 < ((1693256625862 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 206446989420923271590080047676652536214832259336705954785084320077001698571866990382250471909382825636747128675144564294178262246573256735921307875316654257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G028082F01AtanPositive.lo) = N3.frac (1693256625862) 1099511627776 := root129_rdn_cert (1693256625862 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1693256625864 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (554379844650076938251954726852498807018899539374653765168737448992378131504629558847617640278861311415151277017127358641798065901809746297809983702955405505674676794306097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 153538072353314709858622880687673353583919244313633140786954067342241329939886468429622215294833327976421619872680681688816082400948970648261210583418687210190240871350271 rfl
  have hInt17 : (554379844650076938251954726852498807018899539374653765168737448992378131504629558847617640278861311415151277017127358641798065901809746297809983702955405505674676794306097 : Int) * 1099511627776 ≤ (1693256625864 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 206446986076083997501592280185371577596741500227406540468599789288350337196462568007674907041153861376268054654970547311697080004103293829490702320056512789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G028082F01AtanPositive.hi) = N3.frac (1693256625864) 1099511627776 := root129_rup_cert (1693256625864 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G028082F01AtanValue.lo = N3.frac (846628312931) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G028082F01AtanValue.hi = N3.frac (211657078233) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1693256625862 : Int) * 549755813888 = (846628312931 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G028082F01AtanPositive.lo) = q11EdgeS001G028082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1693256625864 : Int) * 137438953472 = (211657078233 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G028082F01AtanPositive.hi) = q11EdgeS001G028082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G028082F01 : EV := ⟨⟨((876154251647 : Rat) / 549755813888), ((1752308503299 : Rat) / 1099511627776)⟩, ⟨((748373663801 : Rat) / 549755813888), ((1496747327603 : Rat) / 1099511627776)⟩, ⟨((846628312931 : Rat) / 549755813888), ((211657078233 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G028082F01AtU_exact : edge q11EdgeS001G028082F01U q11EdgeS001G028082Y = q11EdgeS001G028082F01 := by
  refine q11Edge082_exact q11EdgeS001G028082F01U q11EdgeS001G028082Y q11EdgeS001G028082F01LogArgument q11EdgeS001G028082F01AtanArgument q11EdgeS001G028082F01LogValue q11EdgeS001G028082F01AtanValue q11EdgeS001G028082F01
    q11EdgeS001G028082F01LogArgument_exact q11EdgeS001G028082F01AtanArgument_exact q11EdgeS001G028082F01LogValue_exact q11EdgeS001G028082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F01U = N3.frac (19550663802675740346581) (5013827087476470845000) := rfl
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
  have hInt18 : (0 : Int) * 5013827087476470845000 ≤ (19550663802675740346581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19550663802675740346581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G028082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002765417495294169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002765417495294168 rfl
  have hInt22 : (0 : Int) * 1002765417495294169 ≤ (120424772730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120424772730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G028082F01LogValue.lo = N3.frac (748373663801) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G028082F01LogValue.hi = N3.frac (1496747327603) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (748373663801 : Int) * (549755813888 : Int) = (748373663801 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F01LogValue.lo) = N3.frac (748373663801) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1496747327603 : Int) * (1099511627776 : Int) = (1496747327603 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F01LogValue.hi) = N3.frac (1496747327603) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G028082F01AtanValue.lo = N3.frac (846628312931) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G028082F01AtanValue.hi = N3.frac (211657078233) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((748373663801 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (198617849913 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F01LogValue.lo) - (1 : Rat)) = N3.frac (198617849913) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2756380591169327801442878095360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19550663802675740346581 : Int) * (198617849913 : Int) * (2756380591169327801442878095360000 : Int) = (3883110808859372043963383660697453 : Int) * 5013827087476470845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F01LogValue.lo) - (1 : Rat))) = N3.frac (3883110808859372043963383660697453) (2756380591169327801442878095360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (70604011044296306389417984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (120424772730000000 : Int) * (846628312931 : Int) * (70604011044296306389417984 : Int) = (13057764110079277045546875 : Int) * 1002765417495294169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G028082Y * q11EdgeS001G028082F01AtanValue.lo) = N3.frac (13057764110079277045546875) (70604011044296306389417984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2756380591169327801442878095360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (70604011044296306389417984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2756380591169327801442878095360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3883110808859372043963383660697453 : Int) * 70604011044296306389417984 + (13057764110079277045546875 : Int) * 2756380591169327801442878095360000) * (2756380591169327801442878095360000 : Int) = (4392885919716867019821533660697453 : Int) * 2756380591169327801442878095360000 * 70604011044296306389417984 := rfl
  have hBridge57 : ((q11EdgeS001G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F01AtanValue.lo)) = N3.frac (4392885919716867019821533660697453) (2756380591169327801442878095360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1496747327603 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (397235699827 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F01LogValue.hi) - (1 : Rat)) = N3.frac (397235699827) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5512761182338655602885756190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19550663802675740346581 : Int) * (397235699827 : Int) * (5512761182338655602885756190720000 : Int) = (7766221617738294751729443061741487 : Int) * 5013827087476470845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F01LogValue.hi) - (1 : Rat))) = N3.frac (7766221617738294751729443061741487) (5512761182338655602885756190720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1076711168425518672438624256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (120424772730000000 : Int) * (211657078233 : Int) * (1076711168425518672438624256 : Int) = (199130902678944179578828125 : Int) * 1002765417495294169 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G028082Y * q11EdgeS001G028082F01AtanValue.hi) = N3.frac (199130902678944179578828125) (1076711168425518672438624256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5512761182338655602885756190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1076711168425518672438624256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5512761182338655602885756190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7766221617738294751729443061741487 : Int) * 1076711168425518672438624256 + (199130902678944179578828125 : Int) * 5512761182338655602885756190720000) * (5512761182338655602885756190720000 : Int) = (8785771839454488951173043061741487 : Int) * 5512761182338655602885756190720000 * 1076711168425518672438624256 := rfl
  have hBridge77 : ((q11EdgeS001G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F01AtanValue.hi)) = N3.frac (8785771839454488951173043061741487) (5512761182338655602885756190720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2756380591169327801442878095360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1752308503294 : Int) * 2756380591169327801442878095360000 ≤ (4392885919716867019821533660697453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1607596940471203374253617371414528 rfl
  have hInt80 : (4392885919716867019821533660697453 : Int) * 1099511627776 < ((1752308503294 : Int)+1) * 2756380591169327801442878095360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148783650698124427189260723945471 rfl
  have hBridge81 : (rdn ((q11EdgeS001G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F01AtanValue.lo))) = N3.frac (1752308503294) 1099511627776 := root129_rdn_cert (1752308503294 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5512761182338655602885756190720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1752308503299 : Int)-1) * 5512761182338655602885756190720000 < (8785771839454488951173043061741487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3984415712258281223224203686182911 rfl
  have hInt84 : (8785771839454488951173043061741487 : Int) * 1099511627776 ≤ (1752308503299 : Int) * 5512761182338655602885756190720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1528345470080374379661552504537088 rfl
  have hBridge85 : (rup ((q11EdgeS001G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F01AtanValue.hi))) = N3.frac (1752308503299) 1099511627776 := root129_rup_cert (1752308503299 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G028082F01.g.lo = N3.frac (876154251647) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1752308503294 : Int) * 549755813888 = (876154251647 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F01AtanValue.lo))) = q11EdgeS001G028082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G028082F01.g.hi = N3.frac (1752308503299) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1752308503299 : Int) * 1099511627776 = (1752308503299 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F01AtanValue.hi))) = q11EdgeS001G028082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G028082F01.l.lo = N3.frac (748373663801) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748373663801 : Int) * 549755813888 = (748373663801 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F01LogValue.lo) = q11EdgeS001G028082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G028082F01.l.hi = N3.frac (1496747327603) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1496747327603 : Int) * 1099511627776 = (1496747327603 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F01LogValue.hi) = q11EdgeS001G028082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G028082F01.a.lo = N3.frac (846628312931) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (846628312931 : Int) * 549755813888 = (846628312931 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G028082F01AtanValue.lo = q11EdgeS001G028082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G028082F01.a.hi = N3.frac (211657078233) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (211657078233 : Int) * 137438953472 = (211657078233 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G028082F01AtanValue.hi = q11EdgeS001G028082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G028082F01_exact : edge (q11EdgeS001G028082X + frequencyEdge 1) q11EdgeS001G028082Y = q11EdgeS001G028082F01 := by
  rw [q11EdgeS001G028082F01U_exact]
  exact q11EdgeS001G028082F01AtU_exact

end Li2Lean.P0.Q11Data
end
