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
def q11EdgeS001G028082F00U : Rat := ((14536836715199269501581 : Rat) / 5013827087476470845000)
def q11EdgeS001G028082F00LogArgument : Rat := ((211682174831542291429887071027090340161499561 : Rat) / 25138462063112790426880581496135014025000000)
def q11EdgeS001G028082F00AtanArgument : Rat := ((4845612238399756500527 : Rat) / 200707954550000000000)
theorem q11EdgeS001G028082F00U_exact : q11EdgeS001G028082X + frequencyEdge 0 = q11EdgeS001G028082F00U := by
  have hBridge1 : q11EdgeS001G028082X = N3.frac (12029923171461034079081) (5013827087476470845000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029923171461034079081 : Int) * 2 + (1 : Int) * 5013827087476470845000) * (5013827087476470845000 : Int) = (14536836715199269501581 : Int) * 5013827087476470845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G028082X + frequencyEdge 0) = N3.frac (14536836715199269501581) (5013827087476470845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G028082F00U = N3.frac (14536836715199269501581) (5013827087476470845000) := rfl
  have hInt9 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14536836715199269501581 : Int) * 5013827087476470845000 = (14536836715199269501581 : Int) * 5013827087476470845000 := rfl
  have hBridge12 : (q11EdgeS001G028082X + frequencyEdge 0) = q11EdgeS001G028082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G028082F00LogArgument_exact : q11EdgeS001G028082F00U ^ 2 + q11EdgeS001G028082Y ^ 2 = q11EdgeS001G028082F00LogArgument := by
  have hBridge1 : q11EdgeS001G028082F00U = N3.frac (14536836715199269501581) (5013827087476470845000) := rfl
  have hInt2 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14536836715199269501581 : Int) * (14536836715199269501581 : Int) * (25138462063112790426880581496135014025000000 : Int) = (211319621684365487638564571027090340161499561 : Int) * 5013827087476470845000 * 5013827087476470845000 := rfl
  have hBridge6 : (q11EdgeS001G028082F00U * q11EdgeS001G028082F00U) = N3.frac (211319621684365487638564571027090340161499561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F00U ^ 2) = (q11EdgeS001G028082F00U * q11EdgeS001G028082F00U) := pow_two q11EdgeS001G028082F00U
  have hBridge8 : (q11EdgeS001G028082F00U ^ 2) = N3.frac (211319621684365487638564571027090340161499561) (25138462063112790426880581496135014025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211319621684365487638564571027090340161499561 : Int) * 1005538482524511617075223259845400561 + (14502125887072151652900000000000000 : Int) * 25138462063112790426880581496135014025000000) * (25138462063112790426880581496135014025000000 : Int) = (211682174831542291429887071027090340161499561 : Int) * 25138462063112790426880581496135014025000000 * 1005538482524511617075223259845400561 := rfl
  have hBridge21 : ((q11EdgeS001G028082F00U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = N3.frac (211682174831542291429887071027090340161499561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G028082F00LogArgument = N3.frac (211682174831542291429887071027090340161499561) (25138462063112790426880581496135014025000000) := rfl
  have hInt23 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211682174831542291429887071027090340161499561 : Int) * 25138462063112790426880581496135014025000000 = (211682174831542291429887071027090340161499561 : Int) * 25138462063112790426880581496135014025000000 := rfl
  have hBridge26 : ((q11EdgeS001G028082F00U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = q11EdgeS001G028082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G028082F00AtanArgument_exact : q11EdgeS001G028082F00U / q11EdgeS001G028082Y = q11EdgeS001G028082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G028082F00U = N3.frac (14536836715199269501581) (5013827087476470845000) := rfl
  have hBridge2 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200707954550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (120424772730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14536836715199269501581 : Int) * 1002765417495294169 * (200707954550000000000 : Int) = (4845612238399756500527 : Int) * 5013827087476470845000 * (120424772730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G028082F00U / q11EdgeS001G028082Y) = N3.frac (4845612238399756500527) (200707954550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G028082F00AtanArgument = N3.frac (4845612238399756500527) (200707954550000000000) := rfl
  have hInt10 : (200707954550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (200707954550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4845612238399756500527 : Int) * 200707954550000000000 = (4845612238399756500527 : Int) * 200707954550000000000 := rfl
  have hBridge13 : (q11EdgeS001G028082F00U / q11EdgeS001G028082Y) = q11EdgeS001G028082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G028082F00LogK : Int := 3
def q11EdgeS001G028082F00LogDown : Rat := ((1157325237497 : Rat) / 1099511627776)
def q11EdgeS001G028082F00LogUp : Rat := ((578662618749 : Rat) / 549755813888)
def q11EdgeS001G028082F00LogY : Rat := ((57813609721 : Rat) / 2256836865273)
theorem q11EdgeS001G028082F00LogK_exact : logRed q11EdgeS001G028082F00LogArgument = q11EdgeS001G028082F00LogK := by
  have hBridge1 : q11EdgeS001G028082F00LogArgument = N3.frac (211682174831542291429887071027090340161499561) (25138462063112790426880581496135014025000000) := rfl
  have hInt2 : (25138462063112790426880581496135014025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7530360053809730242976283190649731596761959 : Int) * 211682174831542291429887071027090340161499561 + (63410521672049728797113955516350950639462456 : Int) * 25138462063112790426880581496135014025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G028082F00LogArgument.num = (211682174831542291429887071027090340161499561 : Int) ∧ q11EdgeS001G028082F00LogArgument.den = (25138462063112790426880581496135014025000000 : Nat) := N3.canonical hInt2 (-7530360053809730242976283190649731596761959) (63410521672049728797113955516350950639462456) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211682174831542291429887071027090340161499561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211682174831542291429887071027090340161499561 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211682174831542291429887071027090340161499561 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25138462063112790426880581496135014025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25138462063112790426880581496135014025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25138462063112790426880581496135014025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (201107696504902323415044651969080112200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211682174831542291429887071027090340161499561 : Int) * 1 * (201107696504902323415044651969080112200000000 : Int) = (211682174831542291429887071027090340161499561 : Int) * 25138462063112790426880581496135014025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G028082F00LogArgument / pow2z (3 : Int)) = N3.frac (211682174831542291429887071027090340161499561) (201107696504902323415044651969080112200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (201107696504902323415044651969080112200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201107696504902323415044651969080112199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211682174831542291429887071027090340161499561 : Int) * 3 ≤ (4 : Int) * 201107696504902323415044651969080112200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169384261524982419370517394795049428315501317 rfl
  have hBridge42 : (q11EdgeS001G028082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (201107696504902323415044651969080112200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201107696504902323415044651969080112199999999 rfl
  have hInt45 : (2 : Int) * 201107696504902323415044651969080112200000000 ≤ (211682174831542291429887071027090340161499561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 232831131484822227459571909143110796084498683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G028082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G028082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G028082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211682174831542291429887071027090340161499561 : Int) - (Nat.log2 25138462063112790426880581496135014025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G028082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G028082F00LogDown_exact : rdn (q11EdgeS001G028082F00LogArgument / pow2z q11EdgeS001G028082F00LogK) = q11EdgeS001G028082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G028082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G028082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F00LogArgument = N3.frac (211682174831542291429887071027090340161499561) (25138462063112790426880581496135014025000000) := rfl
  have hInt10 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201107696504902323415044651969080112200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211682174831542291429887071027090340161499561 : Int) * 1 * (201107696504902323415044651969080112200000000 : Int) = (211682174831542291429887071027090340161499561 : Int) * 25138462063112790426880581496135014025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F00LogArgument / pow2z q11EdgeS001G028082F00LogK) = N3.frac (211682174831542291429887071027090340161499561) (201107696504902323415044651969080112200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201107696504902323415044651969080112200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1157325237497 : Int) * 201107696504902323415044651969080112200000000 ≤ (211682174831542291429887071027090340161499561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182205167556452097877678551491521876819406336 rfl
  have hInt18 : (211682174831542291429887071027090340161499561 : Int) * 1099511627776 < ((1157325237497 : Int)+1) * 201107696504902323415044651969080112200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18902528948450225537366100477558235380593663 rfl
  have hBridge19 : (rdn (q11EdgeS001G028082F00LogArgument / pow2z q11EdgeS001G028082F00LogK)) = N3.frac (1157325237497) 1099511627776 := root129_rdn_cert (1157325237497 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082F00LogDown = N3.frac (1157325237497) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1157325237497 : Int) * 1099511627776 = (1157325237497 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G028082F00LogArgument / pow2z q11EdgeS001G028082F00LogK)) = q11EdgeS001G028082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082F00LogUp_exact : rup (q11EdgeS001G028082F00LogArgument / pow2z q11EdgeS001G028082F00LogK) = q11EdgeS001G028082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G028082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G028082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F00LogArgument = N3.frac (211682174831542291429887071027090340161499561) (25138462063112790426880581496135014025000000) := rfl
  have hInt10 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201107696504902323415044651969080112200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211682174831542291429887071027090340161499561 : Int) * 1 * (201107696504902323415044651969080112200000000 : Int) = (211682174831542291429887071027090340161499561 : Int) * 25138462063112790426880581496135014025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F00LogArgument / pow2z q11EdgeS001G028082F00LogK) = N3.frac (211682174831542291429887071027090340161499561) (201107696504902323415044651969080112200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201107696504902323415044651969080112200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1157325237498 : Int)-1) * 201107696504902323415044651969080112200000000 < (211682174831542291429887071027090340161499561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182205167556452097877678551491521876819406335 rfl
  have hInt18 : (211682174831542291429887071027090340161499561 : Int) * 1099511627776 ≤ (1157325237498 : Int) * 201107696504902323415044651969080112200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18902528948450225537366100477558235380593664 rfl
  have hBridge19 : (rup (q11EdgeS001G028082F00LogArgument / pow2z q11EdgeS001G028082F00LogK)) = N3.frac (1157325237498) 1099511627776 := root129_rup_cert (1157325237498 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082F00LogUp = N3.frac (578662618749) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1157325237498 : Int) * 549755813888 = (578662618749 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G028082F00LogArgument / pow2z q11EdgeS001G028082F00LogK)) = q11EdgeS001G028082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082F00LogY_exact : logCoordinate q11EdgeS001G028082F00LogDown = q11EdgeS001G028082F00LogY := by
  have hBridge1 : q11EdgeS001G028082F00LogDown = N3.frac (1157325237497) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1157325237497 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (57813609721 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G028082F00LogDown - (1 : Rat)) = N3.frac (57813609721) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1157325237497 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2256836865273 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G028082F00LogDown + (1 : Rat)) = N3.frac (2256836865273) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57813609721 : Int) * 1099511627776 * (2256836865273 : Int) = (57813609721 : Int) * 1099511627776 * (2256836865273 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G028082F00LogDown - (1 : Rat)) / (q11EdgeS001G028082F00LogDown + (1 : Rat))) = N3.frac (57813609721) (2256836865273) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G028082F00LogDown = ((q11EdgeS001G028082F00LogDown - (1 : Rat)) / (q11EdgeS001G028082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G028082F00LogDown = N3.frac (57813609721) (2256836865273) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G028082F00LogY = N3.frac (57813609721) (2256836865273) := rfl
  have hInt23 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57813609721 : Int) * 2256836865273 = (57813609721 : Int) * 2256836865273 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G028082F00LogDown = q11EdgeS001G028082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G028082F00LogH0 : Rat := ((188564263912458345850345082523424213097616956187047157816772098898263320728206245198147763560294829987041695763591720272402004 : Rat) / 188523009159318510048482793426481407944692142712237768157239186635097746099736708581985702309811529287830396985298477019850695)
def q11EdgeS001G028082F00LogH1 : Rat := ((12342803642579533823852125069771565351133983780149913526383402052942507546149364617285976625198053149 : Rat) / 37013830215323847050455358310216570358572305378040332178172704696309196849778720496632513999715310455)
def q11EdgeS001G028082F00LogH2 : Rat := ((1454110186158230929082423803593150264461045011778094732982078803303511366304 : Rat) / 7267142792374113993251914581929450227979185005198305480683002161339797433895)
def q11EdgeS001G028082F00LogH3 : Rat := ((285505897349334368849170305993195698465227709150935 : Rat) / 1997521188175962931515128607630556068000890165171757)
def q11EdgeS001G028082F00LogH4 : Rat := ((6228502302469846848698932 : Rat) / 56026439001007872687009819)
def q11EdgeS001G028082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082F00LogP1 : Rat := ((3342413468972105697841 : Rat) / 5093312636455261153364529)
def q11EdgeS001G028082F00LogP2 : Rat := ((11171727797566145378511583332950937592061281 : Rat) / 25941833612674843266430241657539689194816755391841)
def q11EdgeS001G028082F00LogP3 : Rat := ((37340533462275162180725809660594001792713211333478479748141394321 : Rat) / 132129868952256618059125719671444549599621545549060099648781857478905407889)
def q11EdgeS001G028082F00LogP4 : Rat := ((124807501982912117333842404604029815031972253293832991330464252068331891277154459360961 : Rat) / 672978731187706310008279242003937642883132825055278766875867358114712669995976736302409345449369281)
def q11EdgeS001G028082F00LogP5 : Rat := ((417158275656448250647921880416204203929930784634040290580421685664748824498062686471108296280580067817385201 : Rat) / 3427691075623972909972414425936025598994402594767959421040712484274504474540667428763376405632936896142370854278154127633649)
def q11EdgeS001G028082F00LogP6 : Rat := ((1394315439247291110677813688382608156612066322054286958554137395763110245514673265181967426759305045565699531928181414570011051041 : Rat) / 17458302269340507399350061708589583121622462005910576048537988723546661638141376867557279141442694134653688510976022938118170966486129451329463436321)
theorem q11EdgeS001G028082F00LogH6_exact : hsum (q11EdgeS001G028082F00LogY ^ 2) 6 0 = q11EdgeS001G028082F00LogH6 := by
  have hBridge1 : q11EdgeS001G028082F00LogY = N3.frac (57813609721) (2256836865273) := rfl
  have hInt2 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57813609721 : Int) * (57813609721 : Int) * (5093312636455261153364529 : Int) = (3342413468972105697841 : Int) * 2256836865273 * 2256836865273 := rfl
  have hBridge6 : (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) = N3.frac (3342413468972105697841) (5093312636455261153364529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F00LogY ^ 2) = (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) := pow_two q11EdgeS001G028082F00LogY
  have hBridge8 : (q11EdgeS001G028082F00LogY ^ 2) = N3.frac (3342413468972105697841) (5093312636455261153364529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G028082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G028082F00LogH5_exact : hsum (q11EdgeS001G028082F00LogY ^ 2) 5 1 = q11EdgeS001G028082F00LogH5 := by
  have hBridge1 : q11EdgeS001G028082F00LogY = N3.frac (57813609721) (2256836865273) := rfl
  have hInt2 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57813609721 : Int) * (57813609721 : Int) * (5093312636455261153364529 : Int) = (3342413468972105697841 : Int) * 2256836865273 * 2256836865273 := rfl
  have hBridge6 : (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) = N3.frac (3342413468972105697841) (5093312636455261153364529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F00LogY ^ 2) = (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) := pow_two q11EdgeS001G028082F00LogY
  have hBridge8 : (q11EdgeS001G028082F00LogY ^ 2) = N3.frac (3342413468972105697841) (5093312636455261153364529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3342413468972105697841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5093312636455261153364529 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G028082F00LogY ^ 2) * q11EdgeS001G028082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082F00LogY ^ 2) * q11EdgeS001G028082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082F00LogY ^ 2) * q11EdgeS001G028082F00LogH6)) = q11EdgeS001G028082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F00LogY ^ 2) 5 0 q11EdgeS001G028082F00LogH6 q11EdgeS001G028082F00LogH5 q11EdgeS001G028082F00LogH6_exact hBridge32
theorem q11EdgeS001G028082F00LogH4_exact : hsum (q11EdgeS001G028082F00LogY ^ 2) 4 2 = q11EdgeS001G028082F00LogH4 := by
  have hBridge1 : q11EdgeS001G028082F00LogY = N3.frac (57813609721) (2256836865273) := rfl
  have hInt2 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57813609721 : Int) * (57813609721 : Int) * (5093312636455261153364529 : Int) = (3342413468972105697841 : Int) * 2256836865273 * 2256836865273 := rfl
  have hBridge6 : (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) = N3.frac (3342413468972105697841) (5093312636455261153364529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F00LogY ^ 2) = (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) := pow_two q11EdgeS001G028082F00LogY
  have hBridge8 : (q11EdgeS001G028082F00LogY ^ 2) = N3.frac (3342413468972105697841) (5093312636455261153364529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F00LogH4 = N3.frac (6228502302469846848698932) (56026439001007872687009819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56026439001007872687009819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3342413468972105697841 : Int) * (1 : Int) * (56026439001007872687009819 : Int) = (3342413468972105697841 : Int) * 5093312636455261153364529 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G028082F00LogY ^ 2) * q11EdgeS001G028082F00LogH5) = N3.frac (3342413468972105697841) (56026439001007872687009819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56026439001007872687009819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56026439001007872687009819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56026439001007872687009819 + (3342413468972105697841 : Int) * 9) * (56026439001007872687009819 : Int) = (6228502302469846848698932 : Int) * 9 * 56026439001007872687009819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082F00LogY ^ 2) * q11EdgeS001G028082F00LogH5)) = N3.frac (6228502302469846848698932) (56026439001007872687009819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56026439001007872687009819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56026439001007872687009819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6228502302469846848698932 : Int) * 56026439001007872687009819 = (6228502302469846848698932 : Int) * 56026439001007872687009819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082F00LogY ^ 2) * q11EdgeS001G028082F00LogH5)) = q11EdgeS001G028082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F00LogY ^ 2) 4 1 q11EdgeS001G028082F00LogH5 q11EdgeS001G028082F00LogH4 q11EdgeS001G028082F00LogH5_exact hBridge32
theorem q11EdgeS001G028082F00LogH3_exact : hsum (q11EdgeS001G028082F00LogY ^ 2) 3 3 = q11EdgeS001G028082F00LogH3 := by
  have hBridge1 : q11EdgeS001G028082F00LogY = N3.frac (57813609721) (2256836865273) := rfl
  have hInt2 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57813609721 : Int) * (57813609721 : Int) * (5093312636455261153364529 : Int) = (3342413468972105697841 : Int) * 2256836865273 * 2256836865273 := rfl
  have hBridge6 : (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) = N3.frac (3342413468972105697841) (5093312636455261153364529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F00LogY ^ 2) = (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) := pow_two q11EdgeS001G028082F00LogY
  have hBridge8 : (q11EdgeS001G028082F00LogY ^ 2) = N3.frac (3342413468972105697841) (5093312636455261153364529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F00LogH3 = N3.frac (285505897349334368849170305993195698465227709150935) (1997521188175962931515128607630556068000890165171757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F00LogH4 = N3.frac (6228502302469846848698932) (56026439001007872687009819) := rfl
  have hInt19 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56026439001007872687009819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (285360169739423275930732658232936581142984309310251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3342413468972105697841 : Int) * (6228502302469846848698932 : Int) * (285360169739423275930732658232936581142984309310251 : Int) = (20818229987298988348235394322731046034771405812 : Int) * 5093312636455261153364529 * 56026439001007872687009819 := rfl
  have hBridge23 : ((q11EdgeS001G028082F00LogY ^ 2) * q11EdgeS001G028082F00LogH4) = N3.frac (20818229987298988348235394322731046034771405812) (285360169739423275930732658232936581142984309310251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (285360169739423275930732658232936581142984309310251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1997521188175962931515128607630556068000890165171757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 285360169739423275930732658232936581142984309310251 + (20818229987298988348235394322731046034771405812 : Int) * 7) * (1997521188175962931515128607630556068000890165171757 : Int) = (285505897349334368849170305993195698465227709150935 : Int) * 7 * 285360169739423275930732658232936581142984309310251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082F00LogY ^ 2) * q11EdgeS001G028082F00LogH4)) = N3.frac (285505897349334368849170305993195698465227709150935) (1997521188175962931515128607630556068000890165171757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1997521188175962931515128607630556068000890165171757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1997521188175962931515128607630556068000890165171757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (285505897349334368849170305993195698465227709150935 : Int) * 1997521188175962931515128607630556068000890165171757 = (285505897349334368849170305993195698465227709150935 : Int) * 1997521188175962931515128607630556068000890165171757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082F00LogY ^ 2) * q11EdgeS001G028082F00LogH4)) = q11EdgeS001G028082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F00LogY ^ 2) 3 2 q11EdgeS001G028082F00LogH4 q11EdgeS001G028082F00LogH3 q11EdgeS001G028082F00LogH4_exact hBridge32
theorem q11EdgeS001G028082F00LogH2_exact : hsum (q11EdgeS001G028082F00LogY ^ 2) 2 4 = q11EdgeS001G028082F00LogH2 := by
  have hBridge1 : q11EdgeS001G028082F00LogY = N3.frac (57813609721) (2256836865273) := rfl
  have hInt2 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57813609721 : Int) * (57813609721 : Int) * (5093312636455261153364529 : Int) = (3342413468972105697841 : Int) * 2256836865273 * 2256836865273 := rfl
  have hBridge6 : (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) = N3.frac (3342413468972105697841) (5093312636455261153364529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F00LogY ^ 2) = (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) := pow_two q11EdgeS001G028082F00LogY
  have hBridge8 : (q11EdgeS001G028082F00LogY ^ 2) = N3.frac (3342413468972105697841) (5093312636455261153364529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F00LogH2 = N3.frac (1454110186158230929082423803593150264461045011778094732982078803303511366304) (7267142792374113993251914581929450227979185005198305480683002161339797433895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F00LogH3 = N3.frac (285505897349334368849170305993195698465227709150935) (1997521188175962931515128607630556068000890165171757) := rfl
  have hInt19 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1997521188175962931515128607630556068000890165171757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1453428558474822798650382916385890045595837001039661096136600432267959486779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3342413468972105697841 : Int) * (285505897349334368849170305993195698465227709150935 : Int) * (1453428558474822798650382916385890045595837001039661096136600432267959486779 : Int) = (136325536681626086408177441452043773041602147686727369095674207110375905 : Int) * 5093312636455261153364529 * 1997521188175962931515128607630556068000890165171757 := rfl
  have hBridge23 : ((q11EdgeS001G028082F00LogY ^ 2) * q11EdgeS001G028082F00LogH3) = N3.frac (136325536681626086408177441452043773041602147686727369095674207110375905) (1453428558474822798650382916385890045595837001039661096136600432267959486779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1453428558474822798650382916385890045595837001039661096136600432267959486779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7267142792374113993251914581929450227979185005198305480683002161339797433895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1453428558474822798650382916385890045595837001039661096136600432267959486779 + (136325536681626086408177441452043773041602147686727369095674207110375905 : Int) * 5) * (7267142792374113993251914581929450227979185005198305480683002161339797433895 : Int) = (1454110186158230929082423803593150264461045011778094732982078803303511366304 : Int) * 5 * 1453428558474822798650382916385890045595837001039661096136600432267959486779 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082F00LogY ^ 2) * q11EdgeS001G028082F00LogH3)) = N3.frac (1454110186158230929082423803593150264461045011778094732982078803303511366304) (7267142792374113993251914581929450227979185005198305480683002161339797433895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7267142792374113993251914581929450227979185005198305480683002161339797433895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7267142792374113993251914581929450227979185005198305480683002161339797433895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1454110186158230929082423803593150264461045011778094732982078803303511366304 : Int) * 7267142792374113993251914581929450227979185005198305480683002161339797433895 = (1454110186158230929082423803593150264461045011778094732982078803303511366304 : Int) * 7267142792374113993251914581929450227979185005198305480683002161339797433895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082F00LogY ^ 2) * q11EdgeS001G028082F00LogH3)) = q11EdgeS001G028082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F00LogY ^ 2) 2 3 q11EdgeS001G028082F00LogH3 q11EdgeS001G028082F00LogH2 q11EdgeS001G028082F00LogH3_exact hBridge32
theorem q11EdgeS001G028082F00LogH1_exact : hsum (q11EdgeS001G028082F00LogY ^ 2) 1 5 = q11EdgeS001G028082F00LogH1 := by
  have hBridge1 : q11EdgeS001G028082F00LogY = N3.frac (57813609721) (2256836865273) := rfl
  have hInt2 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57813609721 : Int) * (57813609721 : Int) * (5093312636455261153364529 : Int) = (3342413468972105697841 : Int) * 2256836865273 * 2256836865273 := rfl
  have hBridge6 : (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) = N3.frac (3342413468972105697841) (5093312636455261153364529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F00LogY ^ 2) = (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) := pow_two q11EdgeS001G028082F00LogY
  have hBridge8 : (q11EdgeS001G028082F00LogY ^ 2) = N3.frac (3342413468972105697841) (5093312636455261153364529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F00LogH1 = N3.frac (12342803642579533823852125069771565351133983780149913526383402052942507546149364617285976625198053149) (37013830215323847050455358310216570358572305378040332178172704696309196849778720496632513999715310455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F00LogH2 = N3.frac (1454110186158230929082423803593150264461045011778094732982078803303511366304) (7267142792374113993251914581929450227979185005198305480683002161339797433895) := rfl
  have hInt19 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7267142792374113993251914581929450227979185005198305480683002161339797433895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37013830215323847050455358310216570358572305378040332178172704696309196849778720496632513999715310455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3342413468972105697841 : Int) * (1454110186158230929082423803593150264461045011778094732982078803303511366304 : Int) * (37013830215323847050455358310216570358572305378040332178172704696309196849778720496632513999715310455 : Int) = (4860237471584807033672299699375231609881987469802800325833820839441929556457785075138625292949664 : Int) * 5093312636455261153364529 * 7267142792374113993251914581929450227979185005198305480683002161339797433895 := rfl
  have hBridge23 : ((q11EdgeS001G028082F00LogY ^ 2) * q11EdgeS001G028082F00LogH2) = N3.frac (4860237471584807033672299699375231609881987469802800325833820839441929556457785075138625292949664) (37013830215323847050455358310216570358572305378040332178172704696309196849778720496632513999715310455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37013830215323847050455358310216570358572305378040332178172704696309196849778720496632513999715310455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37013830215323847050455358310216570358572305378040332178172704696309196849778720496632513999715310455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37013830215323847050455358310216570358572305378040332178172704696309196849778720496632513999715310455 + (4860237471584807033672299699375231609881987469802800325833820839441929556457785075138625292949664 : Int) * 3) * (37013830215323847050455358310216570358572305378040332178172704696309196849778720496632513999715310455 : Int) = (12342803642579533823852125069771565351133983780149913526383402052942507546149364617285976625198053149 : Int) * 3 * 37013830215323847050455358310216570358572305378040332178172704696309196849778720496632513999715310455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082F00LogY ^ 2) * q11EdgeS001G028082F00LogH2)) = N3.frac (12342803642579533823852125069771565351133983780149913526383402052942507546149364617285976625198053149) (37013830215323847050455358310216570358572305378040332178172704696309196849778720496632513999715310455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37013830215323847050455358310216570358572305378040332178172704696309196849778720496632513999715310455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37013830215323847050455358310216570358572305378040332178172704696309196849778720496632513999715310455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12342803642579533823852125069771565351133983780149913526383402052942507546149364617285976625198053149 : Int) * 37013830215323847050455358310216570358572305378040332178172704696309196849778720496632513999715310455 = (12342803642579533823852125069771565351133983780149913526383402052942507546149364617285976625198053149 : Int) * 37013830215323847050455358310216570358572305378040332178172704696309196849778720496632513999715310455 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082F00LogY ^ 2) * q11EdgeS001G028082F00LogH2)) = q11EdgeS001G028082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F00LogY ^ 2) 1 4 q11EdgeS001G028082F00LogH2 q11EdgeS001G028082F00LogH1 q11EdgeS001G028082F00LogH2_exact hBridge32
theorem q11EdgeS001G028082F00LogH0_exact : hsum (q11EdgeS001G028082F00LogY ^ 2) 0 6 = q11EdgeS001G028082F00LogH0 := by
  have hBridge1 : q11EdgeS001G028082F00LogY = N3.frac (57813609721) (2256836865273) := rfl
  have hInt2 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57813609721 : Int) * (57813609721 : Int) * (5093312636455261153364529 : Int) = (3342413468972105697841 : Int) * 2256836865273 * 2256836865273 := rfl
  have hBridge6 : (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) = N3.frac (3342413468972105697841) (5093312636455261153364529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F00LogY ^ 2) = (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) := pow_two q11EdgeS001G028082F00LogY
  have hBridge8 : (q11EdgeS001G028082F00LogY ^ 2) = N3.frac (3342413468972105697841) (5093312636455261153364529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082F00LogH0 = N3.frac (188564263912458345850345082523424213097616956187047157816772098898263320728206245198147763560294829987041695763591720272402004) (188523009159318510048482793426481407944692142712237768157239186635097746099736708581985702309811529287830396985298477019850695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082F00LogH1 = N3.frac (12342803642579533823852125069771565351133983780149913526383402052942507546149364617285976625198053149) (37013830215323847050455358310216570358572305378040332178172704696309196849778720496632513999715310455) := rfl
  have hInt19 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37013830215323847050455358310216570358572305378040332178172704696309196849778720496632513999715310455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (188523009159318510048482793426481407944692142712237768157239186635097746099736708581985702309811529287830396985298477019850695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3342413468972105697841 : Int) * (12342803642579533823852125069771565351133983780149913526383402052942507546149364617285976625198053149 : Int) * (188523009159318510048482793426481407944692142712237768157239186635097746099736708581985702309811529287830396985298477019850695 : Int) = (41254753139835801862289096942805152924813474809389659532912263165574628469536616162061250483300699211298778293243252551309 : Int) * 5093312636455261153364529 * 37013830215323847050455358310216570358572305378040332178172704696309196849778720496632513999715310455 := rfl
  have hBridge23 : ((q11EdgeS001G028082F00LogY ^ 2) * q11EdgeS001G028082F00LogH1) = N3.frac (41254753139835801862289096942805152924813474809389659532912263165574628469536616162061250483300699211298778293243252551309) (188523009159318510048482793426481407944692142712237768157239186635097746099736708581985702309811529287830396985298477019850695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (188523009159318510048482793426481407944692142712237768157239186635097746099736708581985702309811529287830396985298477019850695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (188523009159318510048482793426481407944692142712237768157239186635097746099736708581985702309811529287830396985298477019850695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 188523009159318510048482793426481407944692142712237768157239186635097746099736708581985702309811529287830396985298477019850695 + (41254753139835801862289096942805152924813474809389659532912263165574628469536616162061250483300699211298778293243252551309 : Int) * 1) * (188523009159318510048482793426481407944692142712237768157239186635097746099736708581985702309811529287830396985298477019850695 : Int) = (188564263912458345850345082523424213097616956187047157816772098898263320728206245198147763560294829987041695763591720272402004 : Int) * 1 * 188523009159318510048482793426481407944692142712237768157239186635097746099736708581985702309811529287830396985298477019850695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082F00LogY ^ 2) * q11EdgeS001G028082F00LogH1)) = N3.frac (188564263912458345850345082523424213097616956187047157816772098898263320728206245198147763560294829987041695763591720272402004) (188523009159318510048482793426481407944692142712237768157239186635097746099736708581985702309811529287830396985298477019850695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (188523009159318510048482793426481407944692142712237768157239186635097746099736708581985702309811529287830396985298477019850695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (188523009159318510048482793426481407944692142712237768157239186635097746099736708581985702309811529287830396985298477019850695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (188564263912458345850345082523424213097616956187047157816772098898263320728206245198147763560294829987041695763591720272402004 : Int) * 188523009159318510048482793426481407944692142712237768157239186635097746099736708581985702309811529287830396985298477019850695 = (188564263912458345850345082523424213097616956187047157816772098898263320728206245198147763560294829987041695763591720272402004 : Int) * 188523009159318510048482793426481407944692142712237768157239186635097746099736708581985702309811529287830396985298477019850695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082F00LogY ^ 2) * q11EdgeS001G028082F00LogH1)) = q11EdgeS001G028082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082F00LogY ^ 2) 0 5 q11EdgeS001G028082F00LogH1 q11EdgeS001G028082F00LogH0 q11EdgeS001G028082F00LogH1_exact hBridge32
theorem q11EdgeS001G028082F00LogP0_exact : (q11EdgeS001G028082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G028082F00LogP0 := by
  have hBridge1 : q11EdgeS001G028082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G028082F00LogP1_exact : (q11EdgeS001G028082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G028082F00LogP1 := by
  have hBridge1 : q11EdgeS001G028082F00LogP1 = N3.frac (3342413468972105697841) (5093312636455261153364529) := rfl
  have hBridge2 : q11EdgeS001G028082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082F00LogY = N3.frac (57813609721) (2256836865273) := rfl
  have hInt4 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57813609721 : Int) * (57813609721 : Int) * (5093312636455261153364529 : Int) = (3342413468972105697841 : Int) * 2256836865273 * 2256836865273 := rfl
  have hBridge8 : (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) = N3.frac (3342413468972105697841) (5093312636455261153364529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F00LogY ^ 2) = (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) := pow_two q11EdgeS001G028082F00LogY
  have hBridge10 : (q11EdgeS001G028082F00LogY ^ 2) = N3.frac (3342413468972105697841) (5093312636455261153364529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3342413468972105697841 : Int) * (5093312636455261153364529 : Int) = (3342413468972105697841 : Int) * 1 * 5093312636455261153364529 := rfl
  have hBridge15 : (q11EdgeS001G028082F00LogP0 * (q11EdgeS001G028082F00LogY ^ 2)) = N3.frac (3342413468972105697841) (5093312636455261153364529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3342413468972105697841 : Int) * 5093312636455261153364529 = (3342413468972105697841 : Int) * 5093312636455261153364529 := rfl
  have hBridge19 : (q11EdgeS001G028082F00LogP0 * (q11EdgeS001G028082F00LogY ^ 2)) = q11EdgeS001G028082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F00LogY ^ 2) 0 q11EdgeS001G028082F00LogP0 q11EdgeS001G028082F00LogP1 q11EdgeS001G028082F00LogP0_exact hBridge19
theorem q11EdgeS001G028082F00LogP2_exact : (q11EdgeS001G028082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G028082F00LogP2 := by
  have hBridge1 : q11EdgeS001G028082F00LogP2 = N3.frac (11171727797566145378511583332950937592061281) (25941833612674843266430241657539689194816755391841) := rfl
  have hBridge2 : q11EdgeS001G028082F00LogP1 = N3.frac (3342413468972105697841) (5093312636455261153364529) := rfl
  have hBridge3 : q11EdgeS001G028082F00LogY = N3.frac (57813609721) (2256836865273) := rfl
  have hInt4 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57813609721 : Int) * (57813609721 : Int) * (5093312636455261153364529 : Int) = (3342413468972105697841 : Int) * 2256836865273 * 2256836865273 := rfl
  have hBridge8 : (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) = N3.frac (3342413468972105697841) (5093312636455261153364529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F00LogY ^ 2) = (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) := pow_two q11EdgeS001G028082F00LogY
  have hBridge10 : (q11EdgeS001G028082F00LogY ^ 2) = N3.frac (3342413468972105697841) (5093312636455261153364529) := hBridge9.trans hBridge8
  have hInt11 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25941833612674843266430241657539689194816755391841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3342413468972105697841 : Int) * (3342413468972105697841 : Int) * (25941833612674843266430241657539689194816755391841 : Int) = (11171727797566145378511583332950937592061281 : Int) * 5093312636455261153364529 * 5093312636455261153364529 := rfl
  have hBridge15 : (q11EdgeS001G028082F00LogP1 * (q11EdgeS001G028082F00LogY ^ 2)) = N3.frac (11171727797566145378511583332950937592061281) (25941833612674843266430241657539689194816755391841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25941833612674843266430241657539689194816755391841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25941833612674843266430241657539689194816755391841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11171727797566145378511583332950937592061281 : Int) * 25941833612674843266430241657539689194816755391841 = (11171727797566145378511583332950937592061281 : Int) * 25941833612674843266430241657539689194816755391841 := rfl
  have hBridge19 : (q11EdgeS001G028082F00LogP1 * (q11EdgeS001G028082F00LogY ^ 2)) = q11EdgeS001G028082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F00LogY ^ 2) 1 q11EdgeS001G028082F00LogP1 q11EdgeS001G028082F00LogP2 q11EdgeS001G028082F00LogP1_exact hBridge19
theorem q11EdgeS001G028082F00LogP3_exact : (q11EdgeS001G028082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G028082F00LogP3 := by
  have hBridge1 : q11EdgeS001G028082F00LogP3 = N3.frac (37340533462275162180725809660594001792713211333478479748141394321) (132129868952256618059125719671444549599621545549060099648781857478905407889) := rfl
  have hBridge2 : q11EdgeS001G028082F00LogP2 = N3.frac (11171727797566145378511583332950937592061281) (25941833612674843266430241657539689194816755391841) := rfl
  have hBridge3 : q11EdgeS001G028082F00LogY = N3.frac (57813609721) (2256836865273) := rfl
  have hInt4 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57813609721 : Int) * (57813609721 : Int) * (5093312636455261153364529 : Int) = (3342413468972105697841 : Int) * 2256836865273 * 2256836865273 := rfl
  have hBridge8 : (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) = N3.frac (3342413468972105697841) (5093312636455261153364529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F00LogY ^ 2) = (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) := pow_two q11EdgeS001G028082F00LogY
  have hBridge10 : (q11EdgeS001G028082F00LogY ^ 2) = N3.frac (3342413468972105697841) (5093312636455261153364529) := hBridge9.trans hBridge8
  have hInt11 : (25941833612674843266430241657539689194816755391841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132129868952256618059125719671444549599621545549060099648781857478905407889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11171727797566145378511583332950937592061281 : Int) * (3342413468972105697841 : Int) * (132129868952256618059125719671444549599621545549060099648781857478905407889 : Int) = (37340533462275162180725809660594001792713211333478479748141394321 : Int) * 25941833612674843266430241657539689194816755391841 * 5093312636455261153364529 := rfl
  have hBridge15 : (q11EdgeS001G028082F00LogP2 * (q11EdgeS001G028082F00LogY ^ 2)) = N3.frac (37340533462275162180725809660594001792713211333478479748141394321) (132129868952256618059125719671444549599621545549060099648781857478905407889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132129868952256618059125719671444549599621545549060099648781857478905407889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (132129868952256618059125719671444549599621545549060099648781857478905407889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37340533462275162180725809660594001792713211333478479748141394321 : Int) * 132129868952256618059125719671444549599621545549060099648781857478905407889 = (37340533462275162180725809660594001792713211333478479748141394321 : Int) * 132129868952256618059125719671444549599621545549060099648781857478905407889 := rfl
  have hBridge19 : (q11EdgeS001G028082F00LogP2 * (q11EdgeS001G028082F00LogY ^ 2)) = q11EdgeS001G028082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F00LogY ^ 2) 2 q11EdgeS001G028082F00LogP2 q11EdgeS001G028082F00LogP3 q11EdgeS001G028082F00LogP2_exact hBridge19
theorem q11EdgeS001G028082F00LogP4_exact : (q11EdgeS001G028082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G028082F00LogP4 := by
  have hBridge1 : q11EdgeS001G028082F00LogP4 = N3.frac (124807501982912117333842404604029815031972253293832991330464252068331891277154459360961) (672978731187706310008279242003937642883132825055278766875867358114712669995976736302409345449369281) := rfl
  have hBridge2 : q11EdgeS001G028082F00LogP3 = N3.frac (37340533462275162180725809660594001792713211333478479748141394321) (132129868952256618059125719671444549599621545549060099648781857478905407889) := rfl
  have hBridge3 : q11EdgeS001G028082F00LogY = N3.frac (57813609721) (2256836865273) := rfl
  have hInt4 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57813609721 : Int) * (57813609721 : Int) * (5093312636455261153364529 : Int) = (3342413468972105697841 : Int) * 2256836865273 * 2256836865273 := rfl
  have hBridge8 : (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) = N3.frac (3342413468972105697841) (5093312636455261153364529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F00LogY ^ 2) = (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) := pow_two q11EdgeS001G028082F00LogY
  have hBridge10 : (q11EdgeS001G028082F00LogY ^ 2) = N3.frac (3342413468972105697841) (5093312636455261153364529) := hBridge9.trans hBridge8
  have hInt11 : (132129868952256618059125719671444549599621545549060099648781857478905407889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (672978731187706310008279242003937642883132825055278766875867358114712669995976736302409345449369281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37340533462275162180725809660594001792713211333478479748141394321 : Int) * (3342413468972105697841 : Int) * (672978731187706310008279242003937642883132825055278766875867358114712669995976736302409345449369281 : Int) = (124807501982912117333842404604029815031972253293832991330464252068331891277154459360961 : Int) * 132129868952256618059125719671444549599621545549060099648781857478905407889 * 5093312636455261153364529 := rfl
  have hBridge15 : (q11EdgeS001G028082F00LogP3 * (q11EdgeS001G028082F00LogY ^ 2)) = N3.frac (124807501982912117333842404604029815031972253293832991330464252068331891277154459360961) (672978731187706310008279242003937642883132825055278766875867358114712669995976736302409345449369281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (672978731187706310008279242003937642883132825055278766875867358114712669995976736302409345449369281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (672978731187706310008279242003937642883132825055278766875867358114712669995976736302409345449369281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124807501982912117333842404604029815031972253293832991330464252068331891277154459360961 : Int) * 672978731187706310008279242003937642883132825055278766875867358114712669995976736302409345449369281 = (124807501982912117333842404604029815031972253293832991330464252068331891277154459360961 : Int) * 672978731187706310008279242003937642883132825055278766875867358114712669995976736302409345449369281 := rfl
  have hBridge19 : (q11EdgeS001G028082F00LogP3 * (q11EdgeS001G028082F00LogY ^ 2)) = q11EdgeS001G028082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F00LogY ^ 2) 3 q11EdgeS001G028082F00LogP3 q11EdgeS001G028082F00LogP4 q11EdgeS001G028082F00LogP3_exact hBridge19
theorem q11EdgeS001G028082F00LogP5_exact : (q11EdgeS001G028082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G028082F00LogP5 := by
  have hBridge1 : q11EdgeS001G028082F00LogP5 = N3.frac (417158275656448250647921880416204203929930784634040290580421685664748824498062686471108296280580067817385201) (3427691075623972909972414425936025598994402594767959421040712484274504474540667428763376405632936896142370854278154127633649) := rfl
  have hBridge2 : q11EdgeS001G028082F00LogP4 = N3.frac (124807501982912117333842404604029815031972253293832991330464252068331891277154459360961) (672978731187706310008279242003937642883132825055278766875867358114712669995976736302409345449369281) := rfl
  have hBridge3 : q11EdgeS001G028082F00LogY = N3.frac (57813609721) (2256836865273) := rfl
  have hInt4 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57813609721 : Int) * (57813609721 : Int) * (5093312636455261153364529 : Int) = (3342413468972105697841 : Int) * 2256836865273 * 2256836865273 := rfl
  have hBridge8 : (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) = N3.frac (3342413468972105697841) (5093312636455261153364529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F00LogY ^ 2) = (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) := pow_two q11EdgeS001G028082F00LogY
  have hBridge10 : (q11EdgeS001G028082F00LogY ^ 2) = N3.frac (3342413468972105697841) (5093312636455261153364529) := hBridge9.trans hBridge8
  have hInt11 : (672978731187706310008279242003937642883132825055278766875867358114712669995976736302409345449369281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3427691075623972909972414425936025598994402594767959421040712484274504474540667428763376405632936896142370854278154127633649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124807501982912117333842404604029815031972253293832991330464252068331891277154459360961 : Int) * (3342413468972105697841 : Int) * (3427691075623972909972414425936025598994402594767959421040712484274504474540667428763376405632936896142370854278154127633649 : Int) = (417158275656448250647921880416204203929930784634040290580421685664748824498062686471108296280580067817385201 : Int) * 672978731187706310008279242003937642883132825055278766875867358114712669995976736302409345449369281 * 5093312636455261153364529 := rfl
  have hBridge15 : (q11EdgeS001G028082F00LogP4 * (q11EdgeS001G028082F00LogY ^ 2)) = N3.frac (417158275656448250647921880416204203929930784634040290580421685664748824498062686471108296280580067817385201) (3427691075623972909972414425936025598994402594767959421040712484274504474540667428763376405632936896142370854278154127633649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3427691075623972909972414425936025598994402594767959421040712484274504474540667428763376405632936896142370854278154127633649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3427691075623972909972414425936025598994402594767959421040712484274504474540667428763376405632936896142370854278154127633649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (417158275656448250647921880416204203929930784634040290580421685664748824498062686471108296280580067817385201 : Int) * 3427691075623972909972414425936025598994402594767959421040712484274504474540667428763376405632936896142370854278154127633649 = (417158275656448250647921880416204203929930784634040290580421685664748824498062686471108296280580067817385201 : Int) * 3427691075623972909972414425936025598994402594767959421040712484274504474540667428763376405632936896142370854278154127633649 := rfl
  have hBridge19 : (q11EdgeS001G028082F00LogP4 * (q11EdgeS001G028082F00LogY ^ 2)) = q11EdgeS001G028082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F00LogY ^ 2) 4 q11EdgeS001G028082F00LogP4 q11EdgeS001G028082F00LogP5 q11EdgeS001G028082F00LogP4_exact hBridge19
theorem q11EdgeS001G028082F00LogP6_exact : (q11EdgeS001G028082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G028082F00LogP6 := by
  have hBridge1 : q11EdgeS001G028082F00LogP6 = N3.frac (1394315439247291110677813688382608156612066322054286958554137395763110245514673265181967426759305045565699531928181414570011051041) (17458302269340507399350061708589583121622462005910576048537988723546661638141376867557279141442694134653688510976022938118170966486129451329463436321) := rfl
  have hBridge2 : q11EdgeS001G028082F00LogP5 = N3.frac (417158275656448250647921880416204203929930784634040290580421685664748824498062686471108296280580067817385201) (3427691075623972909972414425936025598994402594767959421040712484274504474540667428763376405632936896142370854278154127633649) := rfl
  have hBridge3 : q11EdgeS001G028082F00LogY = N3.frac (57813609721) (2256836865273) := rfl
  have hInt4 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57813609721 : Int) * (57813609721 : Int) * (5093312636455261153364529 : Int) = (3342413468972105697841 : Int) * 2256836865273 * 2256836865273 := rfl
  have hBridge8 : (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) = N3.frac (3342413468972105697841) (5093312636455261153364529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F00LogY ^ 2) = (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) := pow_two q11EdgeS001G028082F00LogY
  have hBridge10 : (q11EdgeS001G028082F00LogY ^ 2) = N3.frac (3342413468972105697841) (5093312636455261153364529) := hBridge9.trans hBridge8
  have hInt11 : (3427691075623972909972414425936025598994402594767959421040712484274504474540667428763376405632936896142370854278154127633649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17458302269340507399350061708589583121622462005910576048537988723546661638141376867557279141442694134653688510976022938118170966486129451329463436321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (417158275656448250647921880416204203929930784634040290580421685664748824498062686471108296280580067817385201 : Int) * (3342413468972105697841 : Int) * (17458302269340507399350061708589583121622462005910576048537988723546661638141376867557279141442694134653688510976022938118170966486129451329463436321 : Int) = (1394315439247291110677813688382608156612066322054286958554137395763110245514673265181967426759305045565699531928181414570011051041 : Int) * 3427691075623972909972414425936025598994402594767959421040712484274504474540667428763376405632936896142370854278154127633649 * 5093312636455261153364529 := rfl
  have hBridge15 : (q11EdgeS001G028082F00LogP5 * (q11EdgeS001G028082F00LogY ^ 2)) = N3.frac (1394315439247291110677813688382608156612066322054286958554137395763110245514673265181967426759305045565699531928181414570011051041) (17458302269340507399350061708589583121622462005910576048537988723546661638141376867557279141442694134653688510976022938118170966486129451329463436321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17458302269340507399350061708589583121622462005910576048537988723546661638141376867557279141442694134653688510976022938118170966486129451329463436321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17458302269340507399350061708589583121622462005910576048537988723546661638141376867557279141442694134653688510976022938118170966486129451329463436321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1394315439247291110677813688382608156612066322054286958554137395763110245514673265181967426759305045565699531928181414570011051041 : Int) * 17458302269340507399350061708589583121622462005910576048537988723546661638141376867557279141442694134653688510976022938118170966486129451329463436321 = (1394315439247291110677813688382608156612066322054286958554137395763110245514673265181967426759305045565699531928181414570011051041 : Int) * 17458302269340507399350061708589583121622462005910576048537988723546661638141376867557279141442694134653688510976022938118170966486129451329463436321 := rfl
  have hBridge19 : (q11EdgeS001G028082F00LogP5 * (q11EdgeS001G028082F00LogY ^ 2)) = q11EdgeS001G028082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F00LogY ^ 2) 5 q11EdgeS001G028082F00LogP5 q11EdgeS001G028082F00LogP6 q11EdgeS001G028082F00LogP5_exact hBridge19
def q11EdgeS001G028082F00LogPositive : QI := ⟨((585678768637 : Rat) / 274877906944), ((1171357537275 : Rat) / 549755813888)⟩
theorem q11EdgeS001G028082F00LogPositive_exact : logPos q11EdgeS001G028082F00LogArgument q11EdgeS001G028082F00LogK = q11EdgeS001G028082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G028082F00LogArgument q11EdgeS001G028082F00LogK q11EdgeS001G028082F00LogDown q11EdgeS001G028082F00LogUp q11EdgeS001G028082F00LogY q11EdgeS001G028082F00LogH0 q11EdgeS001G028082F00LogP6 q11EdgeS001G028082F00LogPositive
    q11EdgeS001G028082F00LogDown_exact q11EdgeS001G028082F00LogUp_exact q11EdgeS001G028082F00LogY_exact q11EdgeS001G028082F00LogH0_exact q11EdgeS001G028082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F00LogDown = N3.frac (1157325237497) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G028082F00LogUp = N3.frac (578662618749) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G028082F00LogY = N3.frac (57813609721) (2256836865273) := rfl
  have hBridge7 : q11EdgeS001G028082F00LogH0 = N3.frac (188564263912458345850345082523424213097616956187047157816772098898263320728206245198147763560294829987041695763591720272402004) (188523009159318510048482793426481407944692142712237768157239186635097746099736708581985702309811529287830396985298477019850695) := rfl
  have hBridge8 : q11EdgeS001G028082F00LogP6 = N3.frac (1394315439247291110677813688382608156612066322054286958554137395763110245514673265181967426759305045565699531928181414570011051041) (17458302269340507399350061708589583121622462005910576048537988723546661638141376867557279141442694134653688510976022938118170966486129451329463436321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1157325237497 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1157325237496 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G028082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2256836865273 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2256836865272 rfl
  have hInt15 : (0 : Int) * 2256836865273 ≤ (57813609721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57813609721 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G028082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (188523009159318510048482793426481407944692142712237768157239186635097746099736708581985702309811529287830396985298477019850695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (425465677022949453254782858766298711292114533117720236783021423727630194227677455406815329318580407229381383279584164343740869498290414735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57813609721 : Int) * (188564263912458345850345082523424213097616956187047157816772098898263320728206245198147763560294829987041695763591720272402004 : Int) * (425465677022949453254782858766298711292114533117720236783021423727630194227677455406815329318580407229381383279584164343740869498290414735 : Int) = (10901580761162511316661090474180785296547163180149900657441156553706209709269965376280545114563870752564876086230310797015653266474280884 : Int) * 2256836865273 * 188523009159318510048482793426481407944692142712237768157239186635097746099736708581985702309811529287830396985298477019850695 := rfl
  have hBridge21 : (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogH0) = N3.frac (10901580761162511316661090474180785296547163180149900657441156553706209709269965376280545114563870752564876086230310797015653266474280884) (425465677022949453254782858766298711292114533117720236783021423727630194227677455406815329318580407229381383279584164343740869498290414735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (425465677022949453254782858766298711292114533117720236783021423727630194227677455406815329318580407229381383279584164343740869498290414735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (425465677022949453254782858766298711292114533117720236783021423727630194227677455406815329318580407229381383279584164343740869498290414735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (10901580761162511316661090474180785296547163180149900657441156553706209709269965376280545114563870752564876086230310797015653266474280884 : Int) * (425465677022949453254782858766298711292114533117720236783021423727630194227677455406815329318580407229381383279584164343740869498290414735 : Int) = (21803161522325022633322180948361570593094326360299801314882313107412419418539930752561090229127741505129752172460621594031306532948561768 : Int) * 1 * 425465677022949453254782858766298711292114533117720236783021423727630194227677455406815329318580407229381383279584164343740869498290414735 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogH0)) = N3.frac (21803161522325022633322180948361570593094326360299801314882313107412419418539930752561090229127741505129752172460621594031306532948561768) (425465677022949453254782858766298711292114533117720236783021423727630194227677455406815329318580407229381383279584164343740869498290414735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17458302269340507399350061708589583121622462005910576048537988723546661638141376867557279141442694134653688510976022938118170966486129451329463436321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39400540166526932856188454823992425190304307059203768047340149565505270454166988023774085950346558613619573738558102661327156225644837130773269683971756291780633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57813609721 : Int) * (1394315439247291110677813688382608156612066322054286958554137395763110245514673265181967426759305045565699531928181414570011051041 : Int) * (39400540166526932856188454823992425190304307059203768047340149565505270454166988023774085950346558613619573738558102661327156225644837130773269683971756291780633 : Int) = (80610408632607574279199736353703619690441247942614441196789001848459774703281810932063002857597113709521474403248258903236321935541384769561 : Int) * 2256836865273 * 17458302269340507399350061708589583121622462005910576048537988723546661638141376867557279141442694134653688510976022938118170966486129451329463436321 := rfl
  have hBridge31 : (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogP6) = N3.frac (80610408632607574279199736353703619690441247942614441196789001848459774703281810932063002857597113709521474403248258903236321935541384769561) (39400540166526932856188454823992425190304307059203768047340149565505270454166988023774085950346558613619573738558102661327156225644837130773269683971756291780633) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2256836865273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57813609721 : Int) * (57813609721 : Int) * (5093312636455261153364529 : Int) = (3342413468972105697841 : Int) * 2256836865273 * 2256836865273 := rfl
  have hBridge36 : (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) = N3.frac (3342413468972105697841) (5093312636455261153364529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G028082F00LogY ^ 2) = (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogY) := pow_two q11EdgeS001G028082F00LogY
  have hBridge38 : (q11EdgeS001G028082F00LogY ^ 2) = N3.frac (3342413468972105697841) (5093312636455261153364529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5093312636455261153364529 - (3342413468972105697841 : Int) * 1) * (5093312636455261153364529 : Int) = (5089970222986289047666688 : Int) * 1 * 5093312636455261153364529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G028082F00LogY ^ 2)) = N3.frac (5089970222986289047666688) (5093312636455261153364529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39400540166526932856188454823992425190304307059203768047340149565505270454166988023774085950346558613619573738558102661327156225644837130773269683971756291780633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5093312636455261153364529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39374684126354808456070058270170891939816566240098959317632938308476529859204747182123457082373318908346499852475205572758178427153913833810911913678075410251776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5089970222986289047666688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (80610408632607574279199736353703619690441247942614441196789001848459774703281810932063002857597113709521474403248258903236321935541384769561 : Int) * 5093312636455261153364529 * (39374684126354808456070058270170891939816566240098959317632938308476529859204747182123457082373318908346499852475205572758178427153913833810911913678075410251776 : Int) = (80610408632607574279199736353703619690441247942614441196789001848459774703281810932063002857597113709521474403248258903236321935541384769561 : Int) * 39400540166526932856188454823992425190304307059203768047340149565505270454166988023774085950346558613619573738558102661327156225644837130773269683971756291780633 * (5089970222986289047666688 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogP6) / ((1 : Rat) - (q11EdgeS001G028082F00LogY ^ 2))) = N3.frac (80610408632607574279199736353703619690441247942614441196789001848459774703281810932063002857597113709521474403248258903236321935541384769561) (39374684126354808456070058270170891939816566240098959317632938308476529859204747182123457082373318908346499852475205572758178427153913833810911913678075410251776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39374684126354808456070058270170891939816566240098959317632938308476529859204747182123457082373318908346499852475205572758178427153913833810911913678075410251776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19687342063177404228035029135085445969908283120049479658816469154238264929602373591061728541186659454173249926237602786379089213576956916905455956839037705125888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (80610408632607574279199736353703619690441247942614441196789001848459774703281810932063002857597113709521474403248258903236321935541384769561 : Int) * (19687342063177404228035029135085445969908283120049479658816469154238264929602373591061728541186659454173249926237602786379089213576956916905455956839037705125888 : Int) = (80610408632607574279199736353703619690441247942614441196789001848459774703281810932063002857597113709521474403248258903236321935541384769561 : Int) * 1 * 39374684126354808456070058270170891939816566240098959317632938308476529859204747182123457082373318908346499852475205572758178427153913833810911913678075410251776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogP6) / ((1 : Rat) - (q11EdgeS001G028082F00LogY ^ 2)))) = N3.frac (80610408632607574279199736353703619690441247942614441196789001848459774703281810932063002857597113709521474403248258903236321935541384769561) (19687342063177404228035029135085445969908283120049479658816469154238264929602373591061728541186659454173249926237602786379089213576956916905455956839037705125888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G028082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G028082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G028082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G028082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((578662618749 : Int) * 1099511627776 - (1157325237497 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G028082F00LogUp - q11EdgeS001G028082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1157325237497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1157325237497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1157325237497 : Int) = (1 : Int) * 1099511627776 * (1157325237497 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G028082F00LogUp - q11EdgeS001G028082F00LogDown) / q11EdgeS001G028082F00LogDown) = N3.frac (1) (1157325237497) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (425465677022949453254782858766298711292114533117720236783021423727630194227677455406815329318580407229381383279584164343740869498290414735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19687342063177404228035029135085445969908283120049479658816469154238264929602373591061728541186659454173249926237602786379089213576956916905455956839037705125888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2982930615632940034550761990164461510592164109098406008911586235490646201454905089554807354725251432450492413066303452481680183875296502561432720733187531079680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((21803161522325022633322180948361570593094326360299801314882313107412419418539930752561090229127741505129752172460621594031306532948561768 : Int) * 19687342063177404228035029135085445969908283120049479658816469154238264929602373591061728541186659454173249926237602786379089213576956916905455956839037705125888 - (80610408632607574279199736353703619690441247942614441196789001848459774703281810932063002857597113709521474403248258903236321935541384769561 : Int) * 425465677022949453254782858766298711292114533117720236783021423727630194227677455406815329318580407229381383279584164343740869498290414735) * (2982930615632940034550761990164461510592164109098406008911586235490646201454905089554807354725251432450492413066303452481680183875296502561432720733187531079680 : Int) = (152861491619276546576027139057765660906576331757514793694070002483694340540740599711264514869767743715740810499672416643631503219646167872341503938168338180899 : Int) * 425465677022949453254782858766298711292114533117720236783021423727630194227677455406815329318580407229381383279584164343740869498290414735 * 19687342063177404228035029135085445969908283120049479658816469154238264929602373591061728541186659454173249926237602786379089213576956916905455956839037705125888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogP6) / ((1 : Rat) - (q11EdgeS001G028082F00LogY ^ 2))))) = N3.frac (152861491619276546576027139057765660906576331757514793694070002483694340540740599711264514869767743715740810499672416643631503219646167872341503938168338180899) (2982930615632940034550761990164461510592164109098406008911586235490646201454905089554807354725251432450492413066303452481680183875296502561432720733187531079680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G028082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2982930615632940034550761990164461510592164109098406008911586235490646201454905089554807354725251432450492413066303452481680183875296502561432720733187531079680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (284474431575101855712009619728513861712662135038223839656027434872688884873857983546715484116101401562737695032720895050209062945871019607680580209082368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((152861491619276546576027139057765660906576331757514793694070002483694340540740599711264514869767743715740810499672416643631503219646167872341503938168338180899 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2982930615632940034550761990164461510592164109098406008911586235490646201454905089554807354725251432450492413066303452481680183875296502561432720733187531079680) * (284474431575101855712009619728513861712662135038223839656027434872688884873857983546715484116101401562737695032720895050209062945871019607680580209082368000000000000000000000 : Int) = (606125958415510126721382482041417850235973235369775949602573385290111253297190000718858592301595206867425279501383107784721388614042777668721405806933963823637501857804600243 : Int) * 2982930615632940034550761990164461510592164109098406008911586235490646201454905089554807354725251432450492413066303452481680183875296502561432720733187531079680 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogP6) / ((1 : Rat) - (q11EdgeS001G028082F00LogY ^ 2))))) + ((q11EdgeS001G028082F00LogK : Rat) * L2.lo)) = N3.frac (606125958415510126721382482041417850235973235369775949602573385290111253297190000718858592301595206867425279501383107784721388614042777668721405806933963823637501857804600243) (284474431575101855712009619728513861712662135038223839656027434872688884873857983546715484116101401562737695032720895050209062945871019607680580209082368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (425465677022949453254782858766298711292114533117720236783021423727630194227677455406815329318580407229381383279584164343740869498290414735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19687342063177404228035029135085445969908283120049479658816469154238264929602373591061728541186659454173249926237602786379089213576956916905455956839037705125888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (98436710315887021140175145675427229849541415600247398294082345771191324648011867955308642705933297270866249631188013931895446067884784584527279784195188525629440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((21803161522325022633322180948361570593094326360299801314882313107412419418539930752561090229127741505129752172460621594031306532948561768 : Int) * 19687342063177404228035029135085445969908283120049479658816469154238264929602373591061728541186659454173249926237602786379089213576956916905455956839037705125888 + (80610408632607574279199736353703619690441247942614441196789001848459774703281810932063002857597113709521474403248258903236321935541384769561 : Int) * 425465677022949453254782858766298711292114533117720236783021423727630194227677455406815329318580407229381383279584164343740869498290414735) * (98436710315887021140175145675427229849541415600247398294082345771191324648011867955308642705933297270866249631188013931895446067884784584527279784195188525629440 : Int) = (5044429223436126037814999675232342552709016311535024388808722561388057649812329808956326737735153651940076775065160886335054350280806128819632849314969007665277 : Int) * 425465677022949453254782858766298711292114533117720236783021423727630194227677455406815329318580407229381383279584164343740869498290414735 * 19687342063177404228035029135085445969908283120049479658816469154238264929602373591061728541186659454173249926237602786379089213576956916905455956839037705125888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogP6) / ((1 : Rat) - (q11EdgeS001G028082F00LogY ^ 2))))) = N3.frac (5044429223436126037814999675232342552709016311535024388808722561388057649812329808956326737735153651940076775065160886335054350280806128819632849314969007665277) (98436710315887021140175145675427229849541415600247398294082345771191324648011867955308642705933297270866249631188013931895446067884784584527279784195188525629440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (98436710315887021140175145675427229849541415600247398294082345771191324648011867955308642705933297270866249631188013931895446067884784584527279784195188525629440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1157325237497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8948791846898820103652285970493384531776492327295218026734758706471938604364715268664422064175754297351477239198910357445040551625889507684298162199562593239040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((5044429223436126037814999675232342552709016311535024388808722561388057649812329808956326737735153651940076775065160886335054350280806128819632849314969007665277 : Int) * 1157325237497 + (1 : Int) * 98436710315887021140175145675427229849541415600247398294082345771191324648011867955308642705933297270866249631188013931895446067884784584527279784195188525629440) * (8948791846898820103652285970493384531776492327295218026734758706471938604364715268664422064175754297351477239198910357445040551625889507684298162199562593239040 : Int) = (458584474865561944910558995848506108466101578853984761338665535957186662963472093450942772490737029102375605013102528227868513394882858359127000885732025253527 : Int) * 98436710315887021140175145675427229849541415600247398294082345771191324648011867955308642705933297270866249631188013931895446067884784584527279784195188525629440 * 1157325237497 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogP6) / ((1 : Rat) - (q11EdgeS001G028082F00LogY ^ 2))))) + ((q11EdgeS001G028082F00LogUp - q11EdgeS001G028082F00LogDown) / q11EdgeS001G028082F00LogDown)) = N3.frac (458584474865561944910558995848506108466101578853984761338665535957186662963472093450942772490737029102375605013102528227868513394882858359127000885732025253527) (8948791846898820103652285970493384531776492327295218026734758706471938604364715268664422064175754297351477239198910357445040551625889507684298162199562593239040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G028082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8948791846898820103652285970493384531776492327295218026734758706471938604364715268664422064175754297351477239198910357445040551625889507684298162199562593239040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (853423294725305567136028859185541585137986405114671518968082304618066654621573950640146452348304204688213085098162685150627188837613058823041740627247104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((458584474865561944910558995848506108466101578853984761338665535957186662963472093450942772490737029102375605013102528227868513394882858359127000885732025253527 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 8948791846898820103652285970493384531776492327295218026734758706471938604364715268664422064175754297351477239198910357445040551625889507684298162199562593239040) * (853423294725305567136028859185541585137986405114671518968082304618066654621573950640146452348304204688213085098162685150627188837613058823041740627247104000000000000000000000 : Int) = (1818377875247267790252622096909309243958321149733149158264715643606843969492157329201688867772259980473295816045749793056792152316503207675662433165402633737937775509651010791 : Int) * 8948791846898820103652285970493384531776492327295218026734758706471938604364715268664422064175754297351477239198910357445040551625889507684298162199562593239040 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogP6) / ((1 : Rat) - (q11EdgeS001G028082F00LogY ^ 2))))) + ((q11EdgeS001G028082F00LogUp - q11EdgeS001G028082F00LogDown) / q11EdgeS001G028082F00LogDown)) + ((q11EdgeS001G028082F00LogK : Rat) * L2.hi)) = N3.frac (1818377875247267790252622096909309243958321149733149158264715643606843969492157329201688867772259980473295816045749793056792152316503207675662433165402633737937775509651010791) (853423294725305567136028859185541585137986405114671518968082304618066654621573950640146452348304204688213085098162685150627188837613058823041740627247104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (284474431575101855712009619728513861712662135038223839656027434872688884873857983546715484116101401562737695032720895050209062945871019607680580209082368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2342715074548 : Int) * 284474431575101855712009619728513861712662135038223839656027434872688884873857983546715484116101401562737695032720895050209062945871019607680580209082368000000000000000000000 ≤ (606125958415510126721382482041417850235973235369775949602573385290111253297190000718858592301595206867425279501383107784721388614042777668721405806933963823637501857804600243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 260956231785530953271944900506881091382126270660492373520482292457629276134298150692483375065899977067085536940862275447796897632155201544728175675196989032960102921895149568 rfl
  have hInt114 : (606125958415510126721382482041417850235973235369775949602573385290111253297190000718858592301595206867425279501383107784721388614042777668721405806933963823637501857804600243 : Int) * 1099511627776 < ((2342715074548 : Int)+1) * 284474431575101855712009619728513861712662135038223839656027434872688884873857983546715484116101401562737695032720895050209062945871019607680580209082368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23518199789570902440064719221632770330535864377731466135545142415059608739559832854232109050201424495652158091858619602412165313715818062952404533885378967039897078104850431 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogP6) / ((1 : Rat) - (q11EdgeS001G028082F00LogY ^ 2))))) + ((q11EdgeS001G028082F00LogK : Rat) * L2.lo))) = N3.frac (2342715074548) 1099511627776 := root129_rdn_cert (2342715074548 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (853423294725305567136028859185541585137986405114671518968082304618066654621573950640146452348304204688213085098162685150627188837613058823041740627247104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2342715074550 : Int)-1) * 853423294725305567136028859185541585137986405114671518968082304618066654621573950640146452348304204688213085098162685150627188837613058823041740627247104000000000000000000000 < (1818377875247267790252622096909309243958321149733149158264715643606843969492157329201688867772259980473295816045749793056792152316503207675662433165402633737937775509651010791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 740236367348494754269547422900129333296456577283736993050750916339535938790483227140636988578184642693138724707092214605993263954825756284736799633142860016850872496151330815 rfl
  have hInt118 : (1818377875247267790252622096909309243958321149733149158264715643606843969492157329201688867772259980473295816045749793056792152316503207675662433165402633737937775509651010791 : Int) * 1099511627776 ≤ (2342715074550 : Int) * 853423294725305567136028859185541585137986405114671518968082304618066654621573950640146452348304204688213085098162685150627188837613058823041740627247104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113186927376810812866481436285412251841529827830934525917331388278530715831090723499509463770119561995074360391070470544633924882787302538304940994104243983149127503848669184 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogP6) / ((1 : Rat) - (q11EdgeS001G028082F00LogY ^ 2))))) + ((q11EdgeS001G028082F00LogUp - q11EdgeS001G028082F00LogDown) / q11EdgeS001G028082F00LogDown)) + ((q11EdgeS001G028082F00LogK : Rat) * L2.hi))) = N3.frac (2342715074550) 1099511627776 := root129_rup_cert (2342715074550 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G028082F00LogPositive.lo = N3.frac (585678768637) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G028082F00LogPositive.hi = N3.frac (1171357537275) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2342715074548 : Int) * 274877906944 = (585678768637 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogP6) / ((1 : Rat) - (q11EdgeS001G028082F00LogY ^ 2))))) + ((q11EdgeS001G028082F00LogK : Rat) * L2.lo))) = q11EdgeS001G028082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2342715074550 : Int) * 549755813888 = (1171357537275 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082F00LogY * q11EdgeS001G028082F00LogP6) / ((1 : Rat) - (q11EdgeS001G028082F00LogY ^ 2))))) + ((q11EdgeS001G028082F00LogUp - q11EdgeS001G028082F00LogDown) / q11EdgeS001G028082F00LogDown)) + ((q11EdgeS001G028082F00LogK : Rat) * L2.hi))) = q11EdgeS001G028082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G028082F00LogValue : QI := ⟨((585678768637 : Rat) / 274877906944), ((1171357537275 : Rat) / 549755813888)⟩
theorem q11EdgeS001G028082F00LogValue_exact : logI q11EdgeS001G028082F00LogArgument = q11EdgeS001G028082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G028082F00LogArgument q11EdgeS001G028082F00LogK q11EdgeS001G028082F00LogPositive q11EdgeS001G028082F00LogValue q11EdgeS001G028082F00LogK_exact q11EdgeS001G028082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F00LogArgument = N3.frac (211682174831542291429887071027090340161499561) (25138462063112790426880581496135014025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25138462063112790426880581496135014025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25138462063112790426880581496135014024999999 rfl
  have hInt7 : (0 : Int) * 25138462063112790426880581496135014025000000 < (211682174831542291429887071027090340161499561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211682174831542291429887071027090340161499560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G028082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082F00LogPositive.lo = N3.frac (585678768637) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G028082F00LogPositive.hi = N3.frac (1171357537275) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G028082F00LogValue.lo = N3.frac (585678768637) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G028082F00LogValue.hi = N3.frac (1171357537275) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (585678768637 : Int) * 274877906944 = (585678768637 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G028082F00LogPositive.lo = q11EdgeS001G028082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1171357537275 : Int) * 549755813888 = (1171357537275 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G028082F00LogPositive.hi = q11EdgeS001G028082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G028082F00AtanMagnitude : Rat := ((4845612238399756500527 : Rat) / 200707954550000000000)
def q11EdgeS001G028082F00AtanReduced : Rat := ((200707954550000000000 : Rat) / 4845612238399756500527)
def q11EdgeS001G028082F00AtanRatio : Rat := ((200707954550000000000 : Rat) / 4845612238399756500527)
def q11EdgeS001G028082F00AtanDown : Rat := ((45542383285 : Rat) / 1099511627776)
def q11EdgeS001G028082F00AtanUp : Rat := ((22771191643 : Rat) / 549755813888)
def q11EdgeS001G028082F00AtanIndex : Nat := 0
theorem q11EdgeS001G028082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G028082F00AtanArgument = q11EdgeS001G028082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G028082F00AtanArgument = N3.frac (4845612238399756500527) (200707954550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (200707954550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200707954549999999999 rfl
  have hInt5 : (0 : Int) * 200707954550000000000 ≤ (4845612238399756500527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4845612238399756500527 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G028082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G028082F00AtanMagnitude = N3.frac (4845612238399756500527) (200707954550000000000) := rfl
  have hInt8 : (200707954550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (200707954550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4845612238399756500527 : Int) * 200707954550000000000 = (4845612238399756500527 : Int) * 200707954550000000000 := rfl
  have hBridge11 : q11EdgeS001G028082F00AtanArgument = q11EdgeS001G028082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G028082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G028082F00AtanMagnitude = q11EdgeS001G028082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G028082F00AtanMagnitude = N3.frac (4845612238399756500527) (200707954550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (200707954550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200707954549999999999 rfl
  have hInt5 : (1 : Int) * 200707954550000000000 < (4845612238399756500527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4644904283849756500526 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G028082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (200707954550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4845612238399756500527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4845612238399756500527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 200707954550000000000 * (4845612238399756500527 : Int) = (200707954550000000000 : Int) * 1 * (4845612238399756500527 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G028082F00AtanMagnitude) = N3.frac (200707954550000000000) (4845612238399756500527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G028082F00AtanReduced = N3.frac (200707954550000000000) (4845612238399756500527) := rfl
  have hInt14 : (4845612238399756500527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4845612238399756500527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (200707954550000000000 : Int) * 4845612238399756500527 = (200707954550000000000 : Int) * 4845612238399756500527 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G028082F00AtanMagnitude) = q11EdgeS001G028082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G028082F00AtanIndex_exact : atIdx q11EdgeS001G028082F00AtanReduced = q11EdgeS001G028082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G028082F00AtanReduced = N3.frac (200707954550000000000) (4845612238399756500527) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4845612238399756500527 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4845612238399756500526 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (200707954550000000000 : Int) * 8 < (1 : Int) * 4845612238399756500527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3239948601999756500526 rfl
  have hBridge13 : q11EdgeS001G028082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G028082F00AtanIndex]
theorem q11EdgeS001G028082F00AtanRatio_exact : (q11EdgeS001G028082F00AtanReduced - (q11EdgeS001G028082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G028082F00AtanReduced * ((q11EdgeS001G028082F00AtanIndex : Rat) / 4)) = q11EdgeS001G028082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G028082F00AtanReduced = N3.frac (200707954550000000000) (4845612238399756500527) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G028082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G028082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G028082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G028082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4845612238399756500527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4845612238399756500527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((200707954550000000000 : Int) * 1 - (0 : Int) * 4845612238399756500527) * (4845612238399756500527 : Int) = (200707954550000000000 : Int) * 4845612238399756500527 * 1 := rfl
  have hBridge16 : (q11EdgeS001G028082F00AtanReduced - ((q11EdgeS001G028082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (200707954550000000000) (4845612238399756500527) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4845612238399756500527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (200707954550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4845612238399756500527 * 1 := rfl
  have hBridge22 : (q11EdgeS001G028082F00AtanReduced * ((q11EdgeS001G028082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G028082F00AtanReduced * ((q11EdgeS001G028082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4845612238399756500527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4845612238399756500527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (200707954550000000000 : Int) * 1 * (4845612238399756500527 : Int) = (200707954550000000000 : Int) * 4845612238399756500527 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082F00AtanReduced - ((q11EdgeS001G028082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082F00AtanReduced * ((q11EdgeS001G028082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (200707954550000000000) (4845612238399756500527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G028082F00AtanRatio = N3.frac (200707954550000000000) (4845612238399756500527) := rfl
  have hInt35 : (4845612238399756500527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4845612238399756500527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200707954550000000000 : Int) * 4845612238399756500527 = (200707954550000000000 : Int) * 4845612238399756500527 := rfl
  have hBridge38 : ((q11EdgeS001G028082F00AtanReduced - ((q11EdgeS001G028082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082F00AtanReduced * ((q11EdgeS001G028082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G028082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G028082F00AtanDown_exact : rdn q11EdgeS001G028082F00AtanRatio = q11EdgeS001G028082F00AtanDown := by
  have hBridge1 : q11EdgeS001G028082F00AtanRatio = N3.frac (200707954550000000000) (4845612238399756500527) := rfl
  have hInt2 : 0 < (4845612238399756500527 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (45542383285 : Int) * 4845612238399756500527 ≤ (200707954550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3173419983129061508805 rfl
  have hInt4 : (200707954550000000000 : Int) * 1099511627776 < ((45542383285 : Int)+1) * 4845612238399756500527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1672192255270694991721 rfl
  have hBridge5 : (rdn q11EdgeS001G028082F00AtanRatio) = N3.frac (45542383285) 1099511627776 := root129_rdn_cert (45542383285 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082F00AtanDown = N3.frac (45542383285) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45542383285 : Int) * 1099511627776 = (45542383285 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G028082F00AtanRatio) = q11EdgeS001G028082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G028082F00AtanUp_exact : rup q11EdgeS001G028082F00AtanRatio = q11EdgeS001G028082F00AtanUp := by
  have hBridge1 : q11EdgeS001G028082F00AtanRatio = N3.frac (200707954550000000000) (4845612238399756500527) := rfl
  have hInt2 : 0 < (4845612238399756500527 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((45542383286 : Int)-1) * 4845612238399756500527 < (200707954550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3173419983129061508804 rfl
  have hInt4 : (200707954550000000000 : Int) * 1099511627776 ≤ (45542383286 : Int) * 4845612238399756500527 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1672192255270694991722 rfl
  have hBridge5 : (rup q11EdgeS001G028082F00AtanRatio) = N3.frac (45542383286) 1099511627776 := root129_rup_cert (45542383286 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082F00AtanUp = N3.frac (22771191643) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45542383286 : Int) * 549755813888 = (22771191643 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G028082F00AtanRatio) = q11EdgeS001G028082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G028082F00AtanH0 : Rat := ((255496689358216296478797690022397977705582533554478536001062066509607557638760635419984570450957908534128057455402527576799 : Rat) / (99 * 2 ^ 400))
def q11EdgeS001G028082F00AtanH1 : Rat := ((70415101256972103909267959879878582691062563076223378651660627827439021463397175542861965381403753 : Rat) / (99 * 2 ^ 320))
def q11EdgeS001G028082F00AtanH2 : Rat := ((174703787901134475093657368971036687178809953926071415790353783694943258699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G028082F00AtanH3 : Rat := ((144495859965319874760438961734882361456517193462799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G028082F00AtanH4 : Rat := ((13279517037683420295246911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G028082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082F00AtanP1 : Rat := ((2074108675277847391225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G028082F00AtanP2 : Rat := ((4301926796862826994008981926560538207000625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G028082F00AtanP3 : Rat := ((8922663689783431391047459436261329540321962120768937688194515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G028082F00AtanP4 : Rat := ((18506574165566462748423212050691542591144763507836736951447607672914975521758750390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G028082F00AtanP5 : Rat := ((38384646026474290027983549584704401187944959738548155921662554087565790546279194482310353191726105947265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G028082F00AtanP6 : Rat := ((79613927320979678373057616719737307313922496449094760084616187047545391923271281361610479414677400614322176133972586328369140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G028082F00AtanH6_exact : hsum (-q11EdgeS001G028082F00AtanDown ^ 2) 6 0 = q11EdgeS001G028082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G028082F00AtanDown = N3.frac (45542383285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45542383285 : Int) * (45542383285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2074108675277847391225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F00AtanDown ^ 2) = (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) := pow_two q11EdgeS001G028082F00AtanDown
  have hBridge8 : (q11EdgeS001G028082F00AtanDown ^ 2) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F00AtanDown ^ 2)) = N3.frac (-2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G028082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G028082F00AtanH5_exact : hsum (-q11EdgeS001G028082F00AtanDown ^ 2) 5 1 = q11EdgeS001G028082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G028082F00AtanDown = N3.frac (45542383285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45542383285 : Int) * (45542383285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2074108675277847391225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F00AtanDown ^ 2) = (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) := pow_two q11EdgeS001G028082F00AtanDown
  have hBridge8 : (q11EdgeS001G028082F00AtanDown ^ 2) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F00AtanDown ^ 2)) = N3.frac (-2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2074108675277847391225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F00AtanDown ^ 2)) * q11EdgeS001G028082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082F00AtanDown ^ 2)) * q11EdgeS001G028082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082F00AtanDown ^ 2)) * q11EdgeS001G028082F00AtanH6)) = q11EdgeS001G028082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F00AtanDown ^ 2) 5 0 q11EdgeS001G028082F00AtanH6 q11EdgeS001G028082F00AtanH5 q11EdgeS001G028082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1594a7da48286b03 : q11EdgeS001G028082F00AtanH4 = N3.frac (13279517037683420295246911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G028082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F00AtanH4_exact : hsum (-q11EdgeS001G028082F00AtanDown ^ 2) 4 2 = q11EdgeS001G028082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G028082F00AtanDown = N3.frac (45542383285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45542383285 : Int) * (45542383285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2074108675277847391225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F00AtanDown ^ 2) = (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) := pow_two q11EdgeS001G028082F00AtanDown
  have hBridge8 : (q11EdgeS001G028082F00AtanDown ^ 2) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F00AtanDown ^ 2)) = N3.frac (-2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F00AtanH4 = N3.frac (13279517037683420295246911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1594a7da48286b03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2074108675277847391225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2074108675277847391225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F00AtanDown ^ 2)) * q11EdgeS001G028082F00AtanH5) = N3.frac (-2074108675277847391225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2074108675277847391225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13279517037683420295246911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082F00AtanDown ^ 2)) * q11EdgeS001G028082F00AtanH5)) = N3.frac (13279517037683420295246911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13279517037683420295246911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13279517037683420295246911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082F00AtanDown ^ 2)) * q11EdgeS001G028082F00AtanH5)) = q11EdgeS001G028082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F00AtanDown ^ 2) 4 1 q11EdgeS001G028082F00AtanH5 q11EdgeS001G028082F00AtanH4 q11EdgeS001G028082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_21e9f35ec6869fb8 : q11EdgeS001G028082F00AtanH3 = N3.frac (144495859965319874760438961734882361456517193462799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G028082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F00AtanH3_exact : hsum (-q11EdgeS001G028082F00AtanDown ^ 2) 3 3 = q11EdgeS001G028082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G028082F00AtanDown = N3.frac (45542383285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45542383285 : Int) * (45542383285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2074108675277847391225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F00AtanDown ^ 2) = (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) := pow_two q11EdgeS001G028082F00AtanDown
  have hBridge8 : (q11EdgeS001G028082F00AtanDown ^ 2) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F00AtanDown ^ 2)) = N3.frac (-2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F00AtanH3 = N3.frac (144495859965319874760438961734882361456517193462799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21e9f35ec6869fb8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F00AtanH4 = N3.frac (13279517037683420295246911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1594a7da48286b03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2074108675277847391225 : Int) * (13279517037683420295246911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-27543161491359163103690957718522498488589755975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F00AtanDown ^ 2)) * q11EdgeS001G028082F00AtanH4) = N3.frac (-27543161491359163103690957718522498488589755975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-27543161491359163103690957718522498488589755975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144495859965319874760438961734882361456517193462799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082F00AtanDown ^ 2)) * q11EdgeS001G028082F00AtanH4)) = N3.frac (144495859965319874760438961734882361456517193462799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144495859965319874760438961734882361456517193462799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144495859965319874760438961734882361456517193462799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082F00AtanDown ^ 2)) * q11EdgeS001G028082F00AtanH4)) = q11EdgeS001G028082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F00AtanDown ^ 2) 3 2 q11EdgeS001G028082F00AtanH4 q11EdgeS001G028082F00AtanH3 q11EdgeS001G028082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a8292adf97085fa9 : q11EdgeS001G028082F00AtanH2 = N3.frac (174703787901134475093657368971036687178809953926071415790353783694943258699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G028082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F00AtanH2_exact : hsum (-q11EdgeS001G028082F00AtanDown ^ 2) 2 4 = q11EdgeS001G028082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G028082F00AtanDown = N3.frac (45542383285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45542383285 : Int) * (45542383285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2074108675277847391225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F00AtanDown ^ 2) = (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) := pow_two q11EdgeS001G028082F00AtanDown
  have hBridge8 : (q11EdgeS001G028082F00AtanDown ^ 2) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F00AtanDown ^ 2)) = N3.frac (-2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F00AtanH2 = N3.frac (174703787901134475093657368971036687178809953926071415790353783694943258699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a8292adf97085fa9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F00AtanH3 = N3.frac (144495859965319874760438961734882361456517193462799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21e9f35ec6869fb8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2074108675277847391225 : Int) * (144495859965319874760438961734882361456517193462799 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-42814302385114707017816720502449177622190372922972212737046046605219825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F00AtanDown ^ 2)) * q11EdgeS001G028082F00AtanH3) = N3.frac (-42814302385114707017816720502449177622190372922972212737046046605219825) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-42814302385114707017816720502449177622190372922972212737046046605219825 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174703787901134475093657368971036687178809953926071415790353783694943258699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082F00AtanDown ^ 2)) * q11EdgeS001G028082F00AtanH3)) = N3.frac (174703787901134475093657368971036687178809953926071415790353783694943258699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174703787901134475093657368971036687178809953926071415790353783694943258699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174703787901134475093657368971036687178809953926071415790353783694943258699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082F00AtanDown ^ 2)) * q11EdgeS001G028082F00AtanH3)) = q11EdgeS001G028082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F00AtanDown ^ 2) 2 3 q11EdgeS001G028082F00AtanH3 q11EdgeS001G028082F00AtanH2 q11EdgeS001G028082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b74906db5f6d7f57 : q11EdgeS001G028082F00AtanH1 = N3.frac (70415101256972103909267959879878582691062563076223378651660627827439021463397175542861965381403753) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G028082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F00AtanH1_exact : hsum (-q11EdgeS001G028082F00AtanDown ^ 2) 1 5 = q11EdgeS001G028082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G028082F00AtanDown = N3.frac (45542383285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45542383285 : Int) * (45542383285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2074108675277847391225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F00AtanDown ^ 2) = (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) := pow_two q11EdgeS001G028082F00AtanDown
  have hBridge8 : (q11EdgeS001G028082F00AtanDown ^ 2) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F00AtanDown ^ 2)) = N3.frac (-2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F00AtanH1 = N3.frac (70415101256972103909267959879878582691062563076223378651660627827439021463397175542861965381403753) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b74906db5f6d7f57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F00AtanH2 = N3.frac (174703787901134475093657368971036687178809953926071415790353783694943258699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a8292adf97085fa9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2074108675277847391225 : Int) * (174703787901134475093657368971036687178809953926071415790353783694943258699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-72470928417928809767756423716637090826686161546162756591745230694229487363962607895783487503255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F00AtanDown ^ 2)) * q11EdgeS001G028082F00AtanH2) = N3.frac (-72470928417928809767756423716637090826686161546162756591745230694229487363962607895783487503255) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-72470928417928809767756423716637090826686161546162756591745230694229487363962607895783487503255 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (70415101256972103909267959879878582691062563076223378651660627827439021463397175542861965381403753 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082F00AtanDown ^ 2)) * q11EdgeS001G028082F00AtanH2)) = N3.frac (70415101256972103909267959879878582691062563076223378651660627827439021463397175542861965381403753) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (70415101256972103909267959879878582691062563076223378651660627827439021463397175542861965381403753 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (70415101256972103909267959879878582691062563076223378651660627827439021463397175542861965381403753 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082F00AtanDown ^ 2)) * q11EdgeS001G028082F00AtanH2)) = q11EdgeS001G028082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F00AtanDown ^ 2) 1 4 q11EdgeS001G028082F00AtanH2 q11EdgeS001G028082F00AtanH1 q11EdgeS001G028082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bdd12549f6debae1 : q11EdgeS001G028082F00AtanH0 = N3.frac (255496689358216296478797690022397977705582533554478536001062066509607557638760635419984570450957908534128057455402527576799) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G028082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F00AtanH0_exact : hsum (-q11EdgeS001G028082F00AtanDown ^ 2) 0 6 = q11EdgeS001G028082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G028082F00AtanDown = N3.frac (45542383285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45542383285 : Int) * (45542383285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2074108675277847391225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082F00AtanDown ^ 2) = (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) := pow_two q11EdgeS001G028082F00AtanDown
  have hBridge8 : (q11EdgeS001G028082F00AtanDown ^ 2) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082F00AtanDown ^ 2)) = N3.frac (-2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082F00AtanH0 = N3.frac (255496689358216296478797690022397977705582533554478536001062066509607557638760635419984570450957908534128057455402527576799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bdd12549f6debae1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082F00AtanH1 = N3.frac (70415101256972103909267959879878582691062563076223378651660627827439021463397175542861965381403753) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b74906db5f6d7f57
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2074108675277847391225 : Int) * (70415101256972103909267959879878582691062563076223378651660627827439021463397175542861965381403753 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-146048572387653897138308005900197853058339935614591769173209787916556940906642848350319523775736778026356569899474267425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082F00AtanDown ^ 2)) * q11EdgeS001G028082F00AtanH1) = N3.frac (-146048572387653897138308005900197853058339935614591769173209787916556940906642848350319523775736778026356569899474267425) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-146048572387653897138308005900197853058339935614591769173209787916556940906642848350319523775736778026356569899474267425 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (255496689358216296478797690022397977705582533554478536001062066509607557638760635419984570450957908534128057455402527576799 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082F00AtanDown ^ 2)) * q11EdgeS001G028082F00AtanH1)) = N3.frac (255496689358216296478797690022397977705582533554478536001062066509607557638760635419984570450957908534128057455402527576799) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (255496689358216296478797690022397977705582533554478536001062066509607557638760635419984570450957908534128057455402527576799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (255496689358216296478797690022397977705582533554478536001062066509607557638760635419984570450957908534128057455402527576799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082F00AtanDown ^ 2)) * q11EdgeS001G028082F00AtanH1)) = q11EdgeS001G028082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082F00AtanDown ^ 2) 0 5 q11EdgeS001G028082F00AtanH1 q11EdgeS001G028082F00AtanH0 q11EdgeS001G028082F00AtanH1_exact hBridge33
theorem q11EdgeS001G028082F00AtanP0_exact : (q11EdgeS001G028082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G028082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G028082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d03da65e56d3e7c7 : q11EdgeS001G028082F00AtanP1 = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G028082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F00AtanP1_exact : (q11EdgeS001G028082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G028082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G028082F00AtanP1 = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d03da65e56d3e7c7
  have hBridge2 : q11EdgeS001G028082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082F00AtanDown = N3.frac (45542383285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45542383285 : Int) * (45542383285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2074108675277847391225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F00AtanDown ^ 2) = (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) := pow_two q11EdgeS001G028082F00AtanDown
  have hBridge10 : (q11EdgeS001G028082F00AtanDown ^ 2) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2074108675277847391225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2074108675277847391225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F00AtanP0 * (q11EdgeS001G028082F00AtanDown ^ 2)) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2074108675277847391225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2074108675277847391225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F00AtanP0 * (q11EdgeS001G028082F00AtanDown ^ 2)) = q11EdgeS001G028082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F00AtanDown ^ 2) 0 q11EdgeS001G028082F00AtanP0 q11EdgeS001G028082F00AtanP1 q11EdgeS001G028082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_80cc00b1b6b7de4b : q11EdgeS001G028082F00AtanP2 = N3.frac (4301926796862826994008981926560538207000625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G028082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F00AtanP2_exact : (q11EdgeS001G028082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G028082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G028082F00AtanP2 = N3.frac (4301926796862826994008981926560538207000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_80cc00b1b6b7de4b
  have hBridge2 : q11EdgeS001G028082F00AtanP1 = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d03da65e56d3e7c7
  have hBridge3 : q11EdgeS001G028082F00AtanDown = N3.frac (45542383285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45542383285 : Int) * (45542383285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2074108675277847391225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F00AtanDown ^ 2) = (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) := pow_two q11EdgeS001G028082F00AtanDown
  have hBridge10 : (q11EdgeS001G028082F00AtanDown ^ 2) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2074108675277847391225 : Int) * (2074108675277847391225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4301926796862826994008981926560538207000625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F00AtanP1 * (q11EdgeS001G028082F00AtanDown ^ 2)) = N3.frac (4301926796862826994008981926560538207000625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4301926796862826994008981926560538207000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4301926796862826994008981926560538207000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F00AtanP1 * (q11EdgeS001G028082F00AtanDown ^ 2)) = q11EdgeS001G028082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F00AtanDown ^ 2) 1 q11EdgeS001G028082F00AtanP1 q11EdgeS001G028082F00AtanP2 q11EdgeS001G028082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_18eb646e3467c694 : q11EdgeS001G028082F00AtanP3 = N3.frac (8922663689783431391047459436261329540321962120768937688194515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G028082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F00AtanP3_exact : (q11EdgeS001G028082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G028082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G028082F00AtanP3 = N3.frac (8922663689783431391047459436261329540321962120768937688194515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_18eb646e3467c694
  have hBridge2 : q11EdgeS001G028082F00AtanP2 = N3.frac (4301926796862826994008981926560538207000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_80cc00b1b6b7de4b
  have hBridge3 : q11EdgeS001G028082F00AtanDown = N3.frac (45542383285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45542383285 : Int) * (45542383285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2074108675277847391225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F00AtanDown ^ 2) = (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) := pow_two q11EdgeS001G028082F00AtanDown
  have hBridge10 : (q11EdgeS001G028082F00AtanDown ^ 2) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4301926796862826994008981926560538207000625 : Int) * (2074108675277847391225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8922663689783431391047459436261329540321962120768937688194515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F00AtanP2 * (q11EdgeS001G028082F00AtanDown ^ 2)) = N3.frac (8922663689783431391047459436261329540321962120768937688194515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8922663689783431391047459436261329540321962120768937688194515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8922663689783431391047459436261329540321962120768937688194515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F00AtanP2 * (q11EdgeS001G028082F00AtanDown ^ 2)) = q11EdgeS001G028082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F00AtanDown ^ 2) 2 q11EdgeS001G028082F00AtanP2 q11EdgeS001G028082F00AtanP3 q11EdgeS001G028082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2aa82fe71783003a : q11EdgeS001G028082F00AtanP4 = N3.frac (18506574165566462748423212050691542591144763507836736951447607672914975521758750390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G028082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F00AtanP4_exact : (q11EdgeS001G028082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G028082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G028082F00AtanP4 = N3.frac (18506574165566462748423212050691542591144763507836736951447607672914975521758750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2aa82fe71783003a
  have hBridge2 : q11EdgeS001G028082F00AtanP3 = N3.frac (8922663689783431391047459436261329540321962120768937688194515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_18eb646e3467c694
  have hBridge3 : q11EdgeS001G028082F00AtanDown = N3.frac (45542383285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45542383285 : Int) * (45542383285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2074108675277847391225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F00AtanDown ^ 2) = (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) := pow_two q11EdgeS001G028082F00AtanDown
  have hBridge10 : (q11EdgeS001G028082F00AtanDown ^ 2) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8922663689783431391047459436261329540321962120768937688194515625 : Int) * (2074108675277847391225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (18506574165566462748423212050691542591144763507836736951447607672914975521758750390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F00AtanP3 * (q11EdgeS001G028082F00AtanDown ^ 2)) = N3.frac (18506574165566462748423212050691542591144763507836736951447607672914975521758750390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18506574165566462748423212050691542591144763507836736951447607672914975521758750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (18506574165566462748423212050691542591144763507836736951447607672914975521758750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F00AtanP3 * (q11EdgeS001G028082F00AtanDown ^ 2)) = q11EdgeS001G028082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F00AtanDown ^ 2) 3 q11EdgeS001G028082F00AtanP3 q11EdgeS001G028082F00AtanP4 q11EdgeS001G028082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_146a2bae6dbfdc29 : q11EdgeS001G028082F00AtanP5 = N3.frac (38384646026474290027983549584704401187944959738548155921662554087565790546279194482310353191726105947265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G028082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F00AtanP5_exact : (q11EdgeS001G028082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G028082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G028082F00AtanP5 = N3.frac (38384646026474290027983549584704401187944959738548155921662554087565790546279194482310353191726105947265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_146a2bae6dbfdc29
  have hBridge2 : q11EdgeS001G028082F00AtanP4 = N3.frac (18506574165566462748423212050691542591144763507836736951447607672914975521758750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2aa82fe71783003a
  have hBridge3 : q11EdgeS001G028082F00AtanDown = N3.frac (45542383285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45542383285 : Int) * (45542383285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2074108675277847391225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F00AtanDown ^ 2) = (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) := pow_two q11EdgeS001G028082F00AtanDown
  have hBridge10 : (q11EdgeS001G028082F00AtanDown ^ 2) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18506574165566462748423212050691542591144763507836736951447607672914975521758750390625 : Int) * (2074108675277847391225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (38384646026474290027983549584704401187944959738548155921662554087565790546279194482310353191726105947265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F00AtanP4 * (q11EdgeS001G028082F00AtanDown ^ 2)) = N3.frac (38384646026474290027983549584704401187944959738548155921662554087565790546279194482310353191726105947265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38384646026474290027983549584704401187944959738548155921662554087565790546279194482310353191726105947265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (38384646026474290027983549584704401187944959738548155921662554087565790546279194482310353191726105947265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F00AtanP4 * (q11EdgeS001G028082F00AtanDown ^ 2)) = q11EdgeS001G028082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F00AtanDown ^ 2) 4 q11EdgeS001G028082F00AtanP4 q11EdgeS001G028082F00AtanP5 q11EdgeS001G028082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e63b8c34a409f4cc : q11EdgeS001G028082F00AtanP6 = N3.frac (79613927320979678373057616719737307313922496449094760084616187047545391923271281361610479414677400614322176133972586328369140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G028082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F00AtanP6_exact : (q11EdgeS001G028082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G028082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G028082F00AtanP6 = N3.frac (79613927320979678373057616719737307313922496449094760084616187047545391923271281361610479414677400614322176133972586328369140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e63b8c34a409f4cc
  have hBridge2 : q11EdgeS001G028082F00AtanP5 = N3.frac (38384646026474290027983549584704401187944959738548155921662554087565790546279194482310353191726105947265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_146a2bae6dbfdc29
  have hBridge3 : q11EdgeS001G028082F00AtanDown = N3.frac (45542383285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45542383285 : Int) * (45542383285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2074108675277847391225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082F00AtanDown ^ 2) = (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanDown) := pow_two q11EdgeS001G028082F00AtanDown
  have hBridge10 : (q11EdgeS001G028082F00AtanDown ^ 2) = N3.frac (2074108675277847391225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38384646026474290027983549584704401187944959738548155921662554087565790546279194482310353191726105947265625 : Int) * (2074108675277847391225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (79613927320979678373057616719737307313922496449094760084616187047545391923271281361610479414677400614322176133972586328369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082F00AtanP5 * (q11EdgeS001G028082F00AtanDown ^ 2)) = N3.frac (79613927320979678373057616719737307313922496449094760084616187047545391923271281361610479414677400614322176133972586328369140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79613927320979678373057616719737307313922496449094760084616187047545391923271281361610479414677400614322176133972586328369140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (79613927320979678373057616719737307313922496449094760084616187047545391923271281361610479414677400614322176133972586328369140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082F00AtanP5 * (q11EdgeS001G028082F00AtanDown ^ 2)) = q11EdgeS001G028082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082F00AtanDown ^ 2) 5 q11EdgeS001G028082F00AtanP5 q11EdgeS001G028082F00AtanP6 q11EdgeS001G028082F00AtanP5_exact hBridge19
def q11EdgeS001G028082F00AtanSeries : QI := ⟨((182870661759748228871819592376833700174807719971253199466154113280206839987205882801165403855081608293134759876440608230979665272920973907792167248995427398545 : Rat) / (1287 * 2 ^ 520)), ((182870661763765919973986256968107383173590934218454018368253376864970135895868201910670264174398915594878619441739750905514006778381904629860388991527884573807 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS001G028082F00AtanShifted : QI := ⟨((182870661759748228871819592376833700174807719971253199466154113280206839987205882801165403855081608293134759876440608230979665272920973907792167248995427398545 : Rat) / (1287 * 2 ^ 520)), ((182870661763765919973986256968107383173590934218454018368253376864970135895868201910670264174398915594878619441739750905514006778381904629860388991527884573807 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS001G028082F00AtanPositive : QI := ⟨((644313608335468109919258762156465045690963436468312256896832395879082563384760148549716831359998454363425621889698455760274655099747994980650980359101991589733514600292062401 : Rat) / (122737884521484375 * 2 ^ 520)), ((644313608335851266802904215710880168653603958477994454618186276919939342584683569006549177848178544852760509891057191102793823227510123847113941721837887268895440577620044607 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G028082F00AtanValue : QI := ⟨((840796230617 : Rat) / 549755813888), ((420398115309 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_17bcab20d928eb58 : q11EdgeS001G028082F00AtanSeries.lo = N3.frac (182870661759748228871819592376833700174807719971253199466154113280206839987205882801165403855081608293134759876440608230979665272920973907792167248995427398545) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ad5381a6acd4cfc : q11EdgeS001G028082F00AtanSeries.hi = N3.frac (182870661763765919973986256968107383173590934218454018368253376864970135895868201910670264174398915594878619441739750905514006778381904629860388991527884573807) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F00AtanSeries_exact : atser q11EdgeS001G028082F00AtanRatio = q11EdgeS001G028082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G028082F00AtanRatio q11EdgeS001G028082F00AtanDown q11EdgeS001G028082F00AtanUp q11EdgeS001G028082F00AtanH0 q11EdgeS001G028082F00AtanP6 q11EdgeS001G028082F00AtanSeries
    q11EdgeS001G028082F00AtanDown_exact q11EdgeS001G028082F00AtanUp_exact q11EdgeS001G028082F00AtanH0_exact q11EdgeS001G028082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F00AtanDown = N3.frac (45542383285) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G028082F00AtanUp = N3.frac (22771191643) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G028082F00AtanH0 = N3.frac (255496689358216296478797690022397977705582533554478536001062066509607557638760635419984570450957908534128057455402527576799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bdd12549f6debae1
  have hBridge7 : q11EdgeS001G028082F00AtanP6 = N3.frac (79613927320979678373057616719737307313922496449094760084616187047545391923271281361610479414677400614322176133972586328369140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e63b8c34a409f4cc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (45542383285 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45542383285 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G028082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (45542383285 : Int) * (255496689358216296478797690022397977705582533554478536001062066509607557638760635419984570450957908534128057455402527576799 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (11635928154800467238170600274972668935476524627339434914866039800054709524917166430667084256263610365863232495906443704860362331404715 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanH0) = N3.frac (11635928154800467238170600274972668935476524627339434914866039800054709524917166430667084256263610365863232495906443704860362331404715) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (45542383285 : Int) * (79613927320979678373057616719737307313922496449094760084616187047545391923271281361610479414677400614322176133972586328369140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3625807992876189734161815198038900874204492150068725055058709422634564757405164006803541138375840633404955005968659036249338271309814453125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanP6) = N3.frac (3625807992876189734161815198038900874204492150068725055058709422634564757405164006803541138375840633404955005968659036249338271309814453125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3625807992876189734161815198038900874204492150068725055058709422634564757405164006803541138375840633404955005968659036249338271309814453125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3625807992876189734161815198038900874204492150068725055058709422634564757405164006803541138375840633404955005968659036249338271309814453125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanP6) / (13 : Rat)) = N3.frac (3625807992876189734161815198038900874204492150068725055058709422634564757405164006803541138375840633404955005968659036249338271309814453125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((11635928154800467238170600274972668935476524627339434914866039800054709524917166430667084256263610365863232495906443704860362331404715 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3625807992876189734161815198038900874204492150068725055058709422634564757405164006803541138375840633404955005968659036249338271309814453125 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (182870661759748228871819592376833700174807719971253199466154113280206839987205882801165403855081608293134759876440608230979665272920973907792167248995427398545 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanH0) - ((q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanP6) / (13 : Rat))) = N3.frac (182870661759748228871819592376833700174807719971253199466154113280206839987205882801165403855081608293134759876440608230979665272920973907792167248995427398545) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((11635928154800467238170600274972668935476524627339434914866039800054709524917166430667084256263610365863232495906443704860362331404715 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3625807992876189734161815198038900874204492150068725055058709422634564757405164006803541138375840633404955005968659036249338271309814453125 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (182870661759748229589729574966319267538847129182955572558643558993814400888830348482809225821304081640235905274857053645160756454715463085161144968338689117295 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanH0) + ((q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanP6) / (13 : Rat))) = N3.frac (182870661759748229589729574966319267538847129182955572558643558993814400888830348482809225821304081640235905274857053645160756454715463085161144968338689117295) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22771191643 : Int) * 1099511627776 - (45542383285 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G028082F00AtanUp - q11EdgeS001G028082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((182870661759748229589729574966319267538847129182955572558643558993814400888830348482809225821304081640235905274857053645160756454715463085161144968338689117295 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 520 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (182870661763765919973986256968107383173590934218454018368253376864970135895868201910670264174398915594878619441739750905514006778381904629860388991527884573807 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanH0) + ((q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G028082F00AtanUp - q11EdgeS001G028082F00AtanDown)) = N3.frac (182870661763765919973986256968107383173590934218454018368253376864970135895868201910670264174398915594878619441739750905514006778381904629860388991527884573807) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G028082F00AtanSeries.lo = N3.frac (182870661759748228871819592376833700174807719971253199466154113280206839987205882801165403855081608293134759876440608230979665272920973907792167248995427398545) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17bcab20d928eb58
  have hBridge52 : q11EdgeS001G028082F00AtanSeries.hi = N3.frac (182870661763765919973986256968107383173590934218454018368253376864970135895868201910670264174398915594878619441739750905514006778381904629860388991527884573807) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ad5381a6acd4cfc
  have hInt53 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (182870661759748228871819592376833700174807719971253199466154113280206839987205882801165403855081608293134759876440608230979665272920973907792167248995427398545 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (182870661759748228871819592376833700174807719971253199466154113280206839987205882801165403855081608293134759876440608230979665272920973907792167248995427398545 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanH0) - ((q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanP6) / (13 : Rat))) = q11EdgeS001G028082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (182870661763765919973986256968107383173590934218454018368253376864970135895868201910670264174398915594878619441739750905514006778381904629860388991527884573807 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (182870661763765919973986256968107383173590934218454018368253376864970135895868201910670264174398915594878619441739750905514006778381904629860388991527884573807 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanH0) + ((q11EdgeS001G028082F00AtanDown * q11EdgeS001G028082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G028082F00AtanUp - q11EdgeS001G028082F00AtanDown)) = q11EdgeS001G028082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4ef2261a78234fae : q11EdgeS001G028082F00AtanShifted.lo = N3.frac (182870661759748228871819592376833700174807719971253199466154113280206839987205882801165403855081608293134759876440608230979665272920973907792167248995427398545) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2050a2470e8e5082 : q11EdgeS001G028082F00AtanShifted.hi = N3.frac (182870661763765919973986256968107383173590934218454018368253376864970135895868201910670264174398915594878619441739750905514006778381904629860388991527884573807) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F00AtanShifted_exact : atanS q11EdgeS001G028082F00AtanReduced = q11EdgeS001G028082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G028082F00AtanReduced q11EdgeS001G028082F00AtanRatio q11EdgeS001G028082F00AtanIndex q11EdgeS001G028082F00AtanSeries q11EdgeS001G028082F00AtanShifted
    q11EdgeS001G028082F00AtanIndex_exact q11EdgeS001G028082F00AtanRatio_exact q11EdgeS001G028082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F00AtanSeries.lo = N3.frac (182870661759748228871819592376833700174807719971253199466154113280206839987205882801165403855081608293134759876440608230979665272920973907792167248995427398545) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17bcab20d928eb58
  have hBridge5 : q11EdgeS001G028082F00AtanSeries.hi = N3.frac (182870661763765919973986256968107383173590934218454018368253376864970135895868201910670264174398915594878619441739750905514006778381904629860388991527884573807) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ad5381a6acd4cfc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt8 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt9 : ((0 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (182870661759748228871819592376833700174807719971253199466154113280206839987205882801165403855081608293134759876440608230979665272920973907792167248995427398545 : Int) * 1) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (182870661759748228871819592376833700174807719971253199466154113280206839987205882801165403855081608293134759876440608230979665272920973907792167248995427398545 : Int) * 1 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G028082F00AtanSeries.lo) = N3.frac (182870661759748228871819592376833700174807719971253199466154113280206839987205882801165403855081608293134759876440608230979665272920973907792167248995427398545) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt13 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt14 : ((0 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (182870661763765919973986256968107383173590934218454018368253376864970135895868201910670264174398915594878619441739750905514006778381904629860388991527884573807 : Int) * 1) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (182870661763765919973986256968107383173590934218454018368253376864970135895868201910670264174398915594878619441739750905514006778381904629860388991527884573807 : Int) * 1 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G028082F00AtanSeries.hi) = N3.frac (182870661763765919973986256968107383173590934218454018368253376864970135895868201910670264174398915594878619441739750905514006778381904629860388991527884573807) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G028082F00AtanShifted.lo = N3.frac (182870661759748228871819592376833700174807719971253199466154113280206839987205882801165403855081608293134759876440608230979665272920973907792167248995427398545) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ef2261a78234fae
  have hBridge17 : q11EdgeS001G028082F00AtanShifted.hi = N3.frac (182870661763765919973986256968107383173590934218454018368253376864970135895868201910670264174398915594878619441739750905514006778381904629860388991527884573807) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2050a2470e8e5082
  have hInt18 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt19 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt20 : (182870661759748228871819592376833700174807719971253199466154113280206839987205882801165403855081608293134759876440608230979665272920973907792167248995427398545 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (182870661759748228871819592376833700174807719971253199466154113280206839987205882801165403855081608293134759876440608230979665272920973907792167248995427398545 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G028082F00AtanSeries.lo) = q11EdgeS001G028082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt23 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt24 : (182870661763765919973986256968107383173590934218454018368253376864970135895868201910670264174398915594878619441739750905514006778381904629860388991527884573807 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (182870661763765919973986256968107383173590934218454018368253376864970135895868201910670264174398915594878619441739750905514006778381904629860388991527884573807 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G028082F00AtanSeries.hi) = q11EdgeS001G028082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G028082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_21df2dd53adb987c : q11EdgeS001G028082F00AtanPositive.lo = N3.frac (644313608335468109919258762156465045690963436468312256896832395879082563384760148549716831359998454363425621889698455760274655099747994980650980359101991589733514600292062401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cb1b92e186475520 : q11EdgeS001G028082F00AtanPositive.hi = N3.frac (644313608335851266802904215710880168653603958477994454618186276919939342584683569006549177848178544852760509891057191102793823227510123847113941721837887268895440577620044607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082F00AtanPositive_exact : atanP q11EdgeS001G028082F00AtanMagnitude = q11EdgeS001G028082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G028082F00AtanMagnitude q11EdgeS001G028082F00AtanReduced q11EdgeS001G028082F00AtanShifted q11EdgeS001G028082F00AtanPositive
    q11EdgeS001G028082F00AtanReduced_exact q11EdgeS001G028082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F00AtanMagnitude = N3.frac (4845612238399756500527) (200707954550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (200707954550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200707954549999999999 rfl
  have hInt7 : (1 : Int) * 200707954550000000000 < (4845612238399756500527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4644904283849756500526 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G028082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G028082F00AtanShifted.lo = N3.frac (182870661759748228871819592376833700174807719971253199466154113280206839987205882801165403855081608293134759876440608230979665272920973907792167248995427398545) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ef2261a78234fae
  have hBridge24 : q11EdgeS001G028082F00AtanShifted.hi = N3.frac (182870661763765919973986256968107383173590934218454018368253376864970135895868201910670264174398915594878619441739750905514006778381904629860388991527884573807) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2050a2470e8e5082
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) - (182870661763765919973986256968107383173590934218454018368253376864970135895868201910670264174398915594878619441739750905514006778381904629860388991527884573807 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (644313608335468109919258762156465045690963436468312256896832395879082563384760148549716831359998454363425621889698455760274655099747994980650980359101991589733514600292062401 : Int) * 100000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082F00AtanShifted.hi) = N3.frac (644313608335468109919258762156465045690963436468312256896832395879082563384760148549716831359998454363425621889698455760274655099747994980650980359101991589733514600292062401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) - (182870661759748228871819592376833700174807719971253199466154113280206839987205882801165403855081608293134759876440608230979665272920973907792167248995427398545 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (644313608335851266802904215710880168653603958477994454618186276919939342584683569006549177848178544852760509891057191102793823227510123847113941721837887268895440577620044607 : Int) * 200000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082F00AtanShifted.lo) = N3.frac (644313608335851266802904215710880168653603958477994454618186276919939342584683569006549177848178544852760509891057191102793823227510123847113941721837887268895440577620044607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G028082F00AtanPositive.lo = N3.frac (644313608335468109919258762156465045690963436468312256896832395879082563384760148549716831359998454363425621889698455760274655099747994980650980359101991589733514600292062401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21df2dd53adb987c
  have hBridge46 : q11EdgeS001G028082F00AtanPositive.hi = N3.frac (644313608335851266802904215710880168653603958477994454618186276919939342584683569006549177848178544852760509891057191102793823227510123847113941721837887268895440577620044607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb1b92e186475520
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (644313608335468109919258762156465045690963436468312256896832395879082563384760148549716831359998454363425621889698455760274655099747994980650980359101991589733514600292062401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (644313608335468109919258762156465045690963436468312256896832395879082563384760148549716831359998454363425621889698455760274655099747994980650980359101991589733514600292062401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082F00AtanShifted.hi) = q11EdgeS001G028082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (644313608335851266802904215710880168653603958477994454618186276919939342584683569006549177848178544852760509891057191102793823227510123847113941721837887268895440577620044607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (644313608335851266802904215710880168653603958477994454618186276919939342584683569006549177848178544852760509891057191102793823227510123847113941721837887268895440577620044607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082F00AtanShifted.lo) = q11EdgeS001G028082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G028082F00AtanValue_exact : atanI q11EdgeS001G028082F00AtanArgument = q11EdgeS001G028082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G028082F00AtanArgument q11EdgeS001G028082F00AtanMagnitude q11EdgeS001G028082F00AtanPositive q11EdgeS001G028082F00AtanValue
    q11EdgeS001G028082F00AtanMagnitude_exact q11EdgeS001G028082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F00AtanArgument = N3.frac (4845612238399756500527) (200707954550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (200707954550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200707954549999999999 rfl
  have hInt7 : (0 : Int) * 200707954550000000000 ≤ (4845612238399756500527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4845612238399756500527 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G028082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082F00AtanPositive.lo = N3.frac (644313608335468109919258762156465045690963436468312256896832395879082563384760148549716831359998454363425621889698455760274655099747994980650980359101991589733514600292062401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21df2dd53adb987c
  have hBridge10 : q11EdgeS001G028082F00AtanPositive.hi = N3.frac (644313608335851266802904215710880168653603958477994454618186276919939342584683569006549177848178544852760509891057191102793823227510123847113941721837887268895440577620044607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb1b92e186475520
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1681592461234 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (644313608335468109919258762156465045690963436468312256896832395879082563384760148549716831359998454363425621889698455760274655099747994980650980359101991589733514600292062401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 141452406383643057973482731748986414004702041738160301824595436649360700585226094847947527327490987020085302594005783789484385965437464918413171874185667428587535535676850176 rfl
  have hInt13 : (644313608335468109919258762156465045690963436468312256896832395879082563384760148549716831359998454363425621889698455760274655099747994980650980359101991589733514600292062401 : Int) * 1099511627776 < ((1681592461234 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 279832964852590400697214782232725596885579789587582136581904162424611719012055520365529333554852878005233813653211197349401874952017985167550209626567023771412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G028082F00AtanPositive.lo) = N3.frac (1681592461234) 1099511627776 := root129_rdn_cert (1681592461234 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1681592461236 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (644313608335851266802904215710880168653603958477994454618186276919939342584683569006549177848178544852760509891057191102793823227510123847113941721837887268895440577620044607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 141452483978001669779562058051350393118448259467301681185598297367807242025335307582999104208726195955360582516820255287754771139750398387589637354087251043696921888300204031 rfl
  have hInt17 : (644313608335851266802904215710880168653603958477994454618186276919939342584683569006549177848178544852760509891057191102793823227510123847113941721837887268895440577620044607 : Int) * 1099511627776 ≤ (1681592461236 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 279832887258231788891135455930361617771833571858440757220901301706165177571946307630477756673617669069958533730396725851131489777705051698373744146665440156303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G028082F00AtanPositive.hi) = N3.frac (1681592461236) 1099511627776 := root129_rup_cert (1681592461236 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G028082F00AtanValue.lo = N3.frac (840796230617) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G028082F00AtanValue.hi = N3.frac (420398115309) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1681592461234 : Int) * 549755813888 = (840796230617 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G028082F00AtanPositive.lo) = q11EdgeS001G028082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1681592461236 : Int) * 274877906944 = (420398115309 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G028082F00AtanPositive.hi) = q11EdgeS001G028082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G028082F00 : EV := ⟨⟨((410253319267 : Rat) / 1099511627776), ((410253319271 : Rat) / 1099511627776)⟩, ⟨((585678768637 : Rat) / 549755813888), ((1171357537275 : Rat) / 1099511627776)⟩, ⟨((840796230617 : Rat) / 549755813888), ((420398115309 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G028082F00AtU_exact : edge q11EdgeS001G028082F00U q11EdgeS001G028082Y = q11EdgeS001G028082F00 := by
  refine q11Edge082_exact q11EdgeS001G028082F00U q11EdgeS001G028082Y q11EdgeS001G028082F00LogArgument q11EdgeS001G028082F00AtanArgument q11EdgeS001G028082F00LogValue q11EdgeS001G028082F00AtanValue q11EdgeS001G028082F00
    q11EdgeS001G028082F00LogArgument_exact q11EdgeS001G028082F00AtanArgument_exact q11EdgeS001G028082F00LogValue_exact q11EdgeS001G028082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082F00U = N3.frac (14536836715199269501581) (5013827087476470845000) := rfl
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
  have hInt18 : (0 : Int) * 5013827087476470845000 ≤ (14536836715199269501581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14536836715199269501581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G028082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002765417495294169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002765417495294168 rfl
  have hInt22 : (0 : Int) * 1002765417495294169 ≤ (120424772730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120424772730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G028082F00LogValue.lo = N3.frac (585678768637) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G028082F00LogValue.hi = N3.frac (1171357537275) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (585678768637 : Int) * (549755813888 : Int) = (585678768637 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F00LogValue.lo) = N3.frac (585678768637) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1171357537275 : Int) * (1099511627776 : Int) = (1171357537275 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F00LogValue.hi) = N3.frac (1171357537275) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G028082F00AtanValue.lo = N3.frac (840796230617) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G028082F00AtanValue.hi = N3.frac (420398115309) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((585678768637 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (35922954749 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F00LogValue.lo) - (1 : Rat)) = N3.frac (35922954749) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2756380591169327801442878095360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14536836715199269501581 : Int) * (35922954749 : Int) * (2756380591169327801442878095360000 : Int) = (522206127513705158823150046958169 : Int) * 5013827087476470845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F00LogValue.lo) - (1 : Rat))) = N3.frac (522206127513705158823150046958169) (2756380591169327801442878095360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4306844673702074689754497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (120424772730000000 : Int) * (840796230617 : Int) * (4306844673702074689754497024 : Int) = (791036679564788224018828125 : Int) * 1002765417495294169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G028082Y * q11EdgeS001G028082F00AtanValue.lo) = N3.frac (791036679564788224018828125) (4306844673702074689754497024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2756380591169327801442878095360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4306844673702074689754497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2756380591169327801442878095360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((522206127513705158823150046958169 : Int) * 4306844673702074689754497024 + (791036679564788224018828125 : Int) * 2756380591169327801442878095360000) * (2756380591169327801442878095360000 : Int) = (1028469602435169622195200046958169 : Int) * 2756380591169327801442878095360000 * 4306844673702074689754497024 := rfl
  have hBridge57 : ((q11EdgeS001G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F00AtanValue.lo)) = N3.frac (1028469602435169622195200046958169) (2756380591169327801442878095360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1171357537275 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (71845909499 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F00LogValue.hi) - (1 : Rat)) = N3.frac (71845909499) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5512761182338655602885756190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14536836715199269501581 : Int) * (71845909499 : Int) * (5512761182338655602885756190720000 : Int) = (1044412255041947154361499363417919 : Int) * 5013827087476470845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F00LogValue.hi) - (1 : Rat))) = N3.frac (1044412255041947154361499363417919) (5512761182338655602885756190720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2153422336851037344877248512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (120424772730000000 : Int) * (420398115309 : Int) * (2153422336851037344877248512 : Int) = (395518339782864521277890625 : Int) * 1002765417495294169 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G028082Y * q11EdgeS001G028082F00AtanValue.hi) = N3.frac (395518339782864521277890625) (2153422336851037344877248512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5512761182338655602885756190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2153422336851037344877248512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5512761182338655602885756190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1044412255041947154361499363417919 : Int) * 2153422336851037344877248512 + (395518339782864521277890625 : Int) * 5512761182338655602885756190720000) * (5512761182338655602885756190720000 : Int) = (2056939204886080328832899363417919 : Int) * 5512761182338655602885756190720000 * 2153422336851037344877248512 := rfl
  have hBridge77 : ((q11EdgeS001G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F00AtanValue.hi)) = N3.frac (2056939204886080328832899363417919) (5512761182338655602885756190720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2756380591169327801442878095360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (410253319267 : Int) * 2756380591169327801442878095360000 ≤ (1028469602435169622195200046958169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1276485427387091525841083269382144 rfl
  have hInt80 : (1028469602435169622195200046958169 : Int) * 1099511627776 < ((410253319267 : Int)+1) * 2756380591169327801442878095360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1479895163782236275601794825977855 rfl
  have hBridge81 : (rdn ((q11EdgeS001G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F00AtanValue.lo))) = N3.frac (410253319267) 1099511627776 := root129_rdn_cert (410253319267 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5512761182338655602885756190720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((410253319271 : Int)-1) * 5512761182338655602885756190720000 < (2056939204886080328832899363417919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3322192686090057526399135482118143 rfl
  have hInt84 : (2056939204886080328832899363417919 : Int) * 1099511627776 ≤ (410253319271 : Int) * 5512761182338655602885756190720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2190568496248598076486620708601856 rfl
  have hBridge85 : (rup ((q11EdgeS001G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F00AtanValue.hi))) = N3.frac (410253319271) 1099511627776 := root129_rup_cert (410253319271 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G028082F00.g.lo = N3.frac (410253319267) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (410253319267 : Int) * 1099511627776 = (410253319267 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F00AtanValue.lo))) = q11EdgeS001G028082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G028082F00.g.hi = N3.frac (410253319271) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (410253319271 : Int) * 1099511627776 = (410253319271 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G028082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082F00AtanValue.hi))) = q11EdgeS001G028082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G028082F00.l.lo = N3.frac (585678768637) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (585678768637 : Int) * 549755813888 = (585678768637 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F00LogValue.lo) = q11EdgeS001G028082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G028082F00.l.hi = N3.frac (1171357537275) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1171357537275 : Int) * 1099511627776 = (1171357537275 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082F00LogValue.hi) = q11EdgeS001G028082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G028082F00.a.lo = N3.frac (840796230617) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (840796230617 : Int) * 549755813888 = (840796230617 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G028082F00AtanValue.lo = q11EdgeS001G028082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G028082F00.a.hi = N3.frac (420398115309) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (420398115309 : Int) * 274877906944 = (420398115309 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G028082F00AtanValue.hi = q11EdgeS001G028082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G028082F00_exact : edge (q11EdgeS001G028082X + frequencyEdge 0) q11EdgeS001G028082Y = q11EdgeS001G028082F00 := by
  rw [q11EdgeS001G028082F00U_exact]
  exact q11EdgeS001G028082F00AtU_exact

end Li2Lean.P0.Q11Data
end
