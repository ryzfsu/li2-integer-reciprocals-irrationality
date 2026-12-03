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
def q11EdgeS001G028082P04U : Rat := ((8269552855853680945331 : Rat) / 5013827087476470845000)
def q11EdgeS001G028082P04LogArgument : Rat := ((68748057582934574214493411096431229810699561 : Rat) / 25138462063112790426880581496135014025000000)
def q11EdgeS001G028082P04AtanArgument : Rat := ((8269552855853680945331 : Rat) / 602123863650000000000)
theorem q11EdgeS001G028082P04U_exact : q11EdgeS001G028082X - pinnedEdge 4 = q11EdgeS001G028082P04U := by
  have hBridge1 : q11EdgeS001G028082X = N3.frac (12029923171461034079081) (5013827087476470845000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029923171461034079081 : Int) * 32 - (24 : Int) * 5013827087476470845000) * (5013827087476470845000 : Int) = (8269552855853680945331 : Int) * 5013827087476470845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G028082X - pinnedEdge 4) = N3.frac (8269552855853680945331) (5013827087476470845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G028082P04U = N3.frac (8269552855853680945331) (5013827087476470845000) := rfl
  have hInt9 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8269552855853680945331 : Int) * 5013827087476470845000 = (8269552855853680945331 : Int) * 5013827087476470845000 := rfl
  have hBridge12 : (q11EdgeS001G028082X - pinnedEdge 4) = q11EdgeS001G028082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G028082P04LogArgument_exact : q11EdgeS001G028082P04U ^ 2 + q11EdgeS001G028082Y ^ 2 = q11EdgeS001G028082P04LogArgument := by
  have hBridge1 : q11EdgeS001G028082P04U = N3.frac (8269552855853680945331) (5013827087476470845000) := rfl
  have hInt2 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8269552855853680945331 : Int) * (8269552855853680945331 : Int) * (25138462063112790426880581496135014025000000 : Int) = (68385504435757770423170911096431229810699561 : Int) * 5013827087476470845000 * 5013827087476470845000 := rfl
  have hBridge6 : (q11EdgeS001G028082P04U * q11EdgeS001G028082P04U) = N3.frac (68385504435757770423170911096431229810699561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P04U ^ 2) = (q11EdgeS001G028082P04U * q11EdgeS001G028082P04U) := pow_two q11EdgeS001G028082P04U
  have hBridge8 : (q11EdgeS001G028082P04U ^ 2) = N3.frac (68385504435757770423170911096431229810699561) (25138462063112790426880581496135014025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68385504435757770423170911096431229810699561 : Int) * 1005538482524511617075223259845400561 + (14502125887072151652900000000000000 : Int) * 25138462063112790426880581496135014025000000) * (25138462063112790426880581496135014025000000 : Int) = (68748057582934574214493411096431229810699561 : Int) * 25138462063112790426880581496135014025000000 * 1005538482524511617075223259845400561 := rfl
  have hBridge21 : ((q11EdgeS001G028082P04U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = N3.frac (68748057582934574214493411096431229810699561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G028082P04LogArgument = N3.frac (68748057582934574214493411096431229810699561) (25138462063112790426880581496135014025000000) := rfl
  have hInt23 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68748057582934574214493411096431229810699561 : Int) * 25138462063112790426880581496135014025000000 = (68748057582934574214493411096431229810699561 : Int) * 25138462063112790426880581496135014025000000 := rfl
  have hBridge26 : ((q11EdgeS001G028082P04U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = q11EdgeS001G028082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G028082P04AtanArgument_exact : q11EdgeS001G028082P04U / q11EdgeS001G028082Y = q11EdgeS001G028082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G028082P04U = N3.frac (8269552855853680945331) (5013827087476470845000) := rfl
  have hBridge2 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (120424772730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8269552855853680945331 : Int) * 1002765417495294169 * (602123863650000000000 : Int) = (8269552855853680945331 : Int) * 5013827087476470845000 * (120424772730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G028082P04U / q11EdgeS001G028082Y) = N3.frac (8269552855853680945331) (602123863650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G028082P04AtanArgument = N3.frac (8269552855853680945331) (602123863650000000000) := rfl
  have hInt10 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8269552855853680945331 : Int) * 602123863650000000000 = (8269552855853680945331 : Int) * 602123863650000000000 := rfl
  have hBridge13 : (q11EdgeS001G028082P04U / q11EdgeS001G028082Y) = q11EdgeS001G028082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G028082P04LogK : Int := 2
def q11EdgeS001G028082P04LogDown : Rat := ((751729446591 : Rat) / 1099511627776)
def q11EdgeS001G028082P04LogUp : Rat := ((11745772603 : Rat) / 17179869184)
def q11EdgeS001G028082P04LogY : Rat := ((-347782181185 : Rat) / 1851241074367)
theorem q11EdgeS001G028082P04LogK_exact : logRed q11EdgeS001G028082P04LogArgument = q11EdgeS001G028082P04LogK := by
  have hBridge1 : q11EdgeS001G028082P04LogArgument = N3.frac (68748057582934574214493411096431229810699561) (25138462063112790426880581496135014025000000) := rfl
  have hInt2 : (25138462063112790426880581496135014025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9636673720977382851413943767497341623038041 : Int) * 68748057582934574214493411096431229810699561 + (-26354142039971341958502572710395174602245373 : Int) * 25138462063112790426880581496135014025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G028082P04LogArgument.num = (68748057582934574214493411096431229810699561 : Int) ∧ q11EdgeS001G028082P04LogArgument.den = (25138462063112790426880581496135014025000000 : Nat) := N3.canonical hInt2 (9636673720977382851413943767497341623038041) (-26354142039971341958502572710395174602245373) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68748057582934574214493411096431229810699561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68748057582934574214493411096431229810699561 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68748057582934574214493411096431229810699561 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25138462063112790426880581496135014025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25138462063112790426880581496135014025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25138462063112790426880581496135014025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50276924126225580853761162992270028050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68748057582934574214493411096431229810699561 : Int) * 1 * (50276924126225580853761162992270028050000000 : Int) = (68748057582934574214493411096431229810699561 : Int) * 25138462063112790426880581496135014025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G028082P04LogArgument / pow2z (1 : Int)) = N3.frac (68748057582934574214493411096431229810699561) (50276924126225580853761162992270028050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50276924126225580853761162992270028050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50276924126225580853761162992270028049999999 rfl
  have hInt41 : (4 : Int) * 50276924126225580853761162992270028050000000 < (68748057582934574214493411096431229810699561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5136476243901399228435581320213577232098682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G028082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G028082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G028082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68748057582934574214493411096431229810699561 : Int) - (Nat.log2 25138462063112790426880581496135014025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G028082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G028082P04LogDown_exact : rdn (q11EdgeS001G028082P04LogArgument / pow2z q11EdgeS001G028082P04LogK) = q11EdgeS001G028082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G028082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G028082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P04LogArgument = N3.frac (68748057582934574214493411096431229810699561) (25138462063112790426880581496135014025000000) := rfl
  have hInt10 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100553848252451161707522325984540056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68748057582934574214493411096431229810699561 : Int) * 1 * (100553848252451161707522325984540056100000000 : Int) = (68748057582934574214493411096431229810699561 : Int) * 25138462063112790426880581496135014025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P04LogArgument / pow2z q11EdgeS001G028082P04LogK) = N3.frac (68748057582934574214493411096431229810699561) (100553848252451161707522325984540056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100553848252451161707522325984540056100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (751729446591 : Int) * 100553848252451161707522325984540056100000000 ≤ (68748057582934574214493411096431229810699561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40069563836318291728446799878716901298606336 rfl
  have hInt18 : (68748057582934574214493411096431229810699561 : Int) * 1099511627776 < ((751729446591 : Int)+1) * 100553848252451161707522325984540056100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60484284416132869979075526105823154801393663 rfl
  have hBridge19 : (rdn (q11EdgeS001G028082P04LogArgument / pow2z q11EdgeS001G028082P04LogK)) = N3.frac (751729446591) 1099511627776 := root129_rdn_cert (751729446591 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082P04LogDown = N3.frac (751729446591) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751729446591 : Int) * 1099511627776 = (751729446591 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G028082P04LogArgument / pow2z q11EdgeS001G028082P04LogK)) = q11EdgeS001G028082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082P04LogUp_exact : rup (q11EdgeS001G028082P04LogArgument / pow2z q11EdgeS001G028082P04LogK) = q11EdgeS001G028082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G028082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G028082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P04LogArgument = N3.frac (68748057582934574214493411096431229810699561) (25138462063112790426880581496135014025000000) := rfl
  have hInt10 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100553848252451161707522325984540056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68748057582934574214493411096431229810699561 : Int) * 1 * (100553848252451161707522325984540056100000000 : Int) = (68748057582934574214493411096431229810699561 : Int) * 25138462063112790426880581496135014025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P04LogArgument / pow2z q11EdgeS001G028082P04LogK) = N3.frac (68748057582934574214493411096431229810699561) (100553848252451161707522325984540056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100553848252451161707522325984540056100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((751729446592 : Int)-1) * 100553848252451161707522325984540056100000000 < (68748057582934574214493411096431229810699561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40069563836318291728446799878716901298606335 rfl
  have hInt18 : (68748057582934574214493411096431229810699561 : Int) * 1099511627776 ≤ (751729446592 : Int) * 100553848252451161707522325984540056100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60484284416132869979075526105823154801393664 rfl
  have hBridge19 : (rup (q11EdgeS001G028082P04LogArgument / pow2z q11EdgeS001G028082P04LogK)) = N3.frac (751729446592) 1099511627776 := root129_rup_cert (751729446592 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082P04LogUp = N3.frac (11745772603) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751729446592 : Int) * 17179869184 = (11745772603 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G028082P04LogArgument / pow2z q11EdgeS001G028082P04LogK)) = q11EdgeS001G028082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082P04LogY_exact : logCoordinate q11EdgeS001G028082P04LogDown = q11EdgeS001G028082P04LogY := by
  have hBridge1 : q11EdgeS001G028082P04LogDown = N3.frac (751729446591) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751729446591 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-347782181185 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G028082P04LogDown - (1 : Rat)) = N3.frac (-347782181185) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((751729446591 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1851241074367 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G028082P04LogDown + (1 : Rat)) = N3.frac (1851241074367) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-347782181185 : Int) * 1099511627776 * (1851241074367 : Int) = (-347782181185 : Int) * 1099511627776 * (1851241074367 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G028082P04LogDown - (1 : Rat)) / (q11EdgeS001G028082P04LogDown + (1 : Rat))) = N3.frac (-347782181185) (1851241074367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G028082P04LogDown = ((q11EdgeS001G028082P04LogDown - (1 : Rat)) / (q11EdgeS001G028082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G028082P04LogDown = N3.frac (-347782181185) (1851241074367) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G028082P04LogY = N3.frac (-347782181185) (1851241074367) := rfl
  have hInt23 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-347782181185 : Int) * 1851241074367 = (-347782181185 : Int) * 1851241074367 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G028082P04LogDown = q11EdgeS001G028082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G028082P04LogH0 : Rat := ((331552318266177652719923628808750987945313859971318506803163456963436845672321380798780753456279651137813745647531900064971132 : Rat) / 327614421277127708465807752309421420924728402812022027234521292434974088753815635502988573691641745177180553137501909652687157)
def q11EdgeS001G028082P04LogH1 : Rat := ((32557398663168910962649258607214801333536904653900274340979498343177557954894889541861906713663565511 : Rat) / 95595413373668777711522100661296964405968611195797101022213459639571466707030929503605208450781893813)
def q11EdgeS001G028082P04LogH2 : Rat := ((28617068005498946012237796234891694854068623374706240263831789648969210877792 : Rat) / 139470097538111817346659641267620145076615927104970147798070246720240079544585)
def q11EdgeS001G028082P04LogH3 : Rat := ((1195591365829644511519362254457325723208321113885679 : Rat) / 8139264184676183795536792667948388914302199054281653)
def q11EdgeS001G028082P04LogH4 : Rat := ((38786600679606494180995604 : Rat) / 339282258026924958020618211)
def q11EdgeS001G028082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082P04LogP1 : Rat := ((120952445549796168004225 : Rat) / 3427093515423484424450689)
def q11EdgeS001G028082P04LogP2 : Rat := ((14629494084476406845759394512380001619617850625 : Rat) / 11744969963457696674656266476116001319339392574721)
def q11EdgeS001G028082P04LogP3 : Rat := ((1769473086673697740294943030706338936826825890853021529864290418890625 : Rat) / 40251110400609471095717068186903360772472129034623419277942351145812432769)
def q11EdgeS001G028082P04LogP4 : Rat := ((214022097167730181319455288495257012421302748169293326076997272084633729636982063144812890625 : Rat) / 137944319442523488761215152469403989041801747757282974058028080287981914440160071433773749568227841)
def q11EdgeS001G028082P04LogP5 : Rat := ((25886496054133069421927393519597068033853427674548415100021568373089533970322252671027855098079733684414959462890625 : Rat) / 472748082650977934294094880677375787770170855428603213902628127611795221866977829008641520478559516850188388365803621432449)
def q11EdgeS001G028082P04LogP6 : Rat := ((3131035004462543435555707434754789143136058995535501498797428731850013400293245122633903261901949465797442167553760770717382031855712890625 : Rat) / 1620151888482051936719004812527264580859247392074371485380974535421340860946747073787815921078312432839236471862728872802936180951865388014145007361)
theorem q11EdgeS001G028082P04LogH6_exact : hsum (q11EdgeS001G028082P04LogY ^ 2) 6 0 = q11EdgeS001G028082P04LogH6 := by
  have hBridge1 : q11EdgeS001G028082P04LogY = N3.frac (-347782181185) (1851241074367) := rfl
  have hInt2 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347782181185 : Int) * (-347782181185 : Int) * (3427093515423484424450689 : Int) = (120952445549796168004225 : Int) * 1851241074367 * 1851241074367 := rfl
  have hBridge6 : (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) = N3.frac (120952445549796168004225) (3427093515423484424450689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P04LogY ^ 2) = (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) := pow_two q11EdgeS001G028082P04LogY
  have hBridge8 : (q11EdgeS001G028082P04LogY ^ 2) = N3.frac (120952445549796168004225) (3427093515423484424450689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G028082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G028082P04LogH5_exact : hsum (q11EdgeS001G028082P04LogY ^ 2) 5 1 = q11EdgeS001G028082P04LogH5 := by
  have hBridge1 : q11EdgeS001G028082P04LogY = N3.frac (-347782181185) (1851241074367) := rfl
  have hInt2 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347782181185 : Int) * (-347782181185 : Int) * (3427093515423484424450689 : Int) = (120952445549796168004225 : Int) * 1851241074367 * 1851241074367 := rfl
  have hBridge6 : (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) = N3.frac (120952445549796168004225) (3427093515423484424450689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P04LogY ^ 2) = (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) := pow_two q11EdgeS001G028082P04LogY
  have hBridge8 : (q11EdgeS001G028082P04LogY ^ 2) = N3.frac (120952445549796168004225) (3427093515423484424450689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120952445549796168004225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3427093515423484424450689 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G028082P04LogY ^ 2) * q11EdgeS001G028082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082P04LogY ^ 2) * q11EdgeS001G028082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082P04LogY ^ 2) * q11EdgeS001G028082P04LogH6)) = q11EdgeS001G028082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P04LogY ^ 2) 5 0 q11EdgeS001G028082P04LogH6 q11EdgeS001G028082P04LogH5 q11EdgeS001G028082P04LogH6_exact hBridge32
theorem q11EdgeS001G028082P04LogH4_exact : hsum (q11EdgeS001G028082P04LogY ^ 2) 4 2 = q11EdgeS001G028082P04LogH4 := by
  have hBridge1 : q11EdgeS001G028082P04LogY = N3.frac (-347782181185) (1851241074367) := rfl
  have hInt2 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347782181185 : Int) * (-347782181185 : Int) * (3427093515423484424450689 : Int) = (120952445549796168004225 : Int) * 1851241074367 * 1851241074367 := rfl
  have hBridge6 : (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) = N3.frac (120952445549796168004225) (3427093515423484424450689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P04LogY ^ 2) = (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) := pow_two q11EdgeS001G028082P04LogY
  have hBridge8 : (q11EdgeS001G028082P04LogY ^ 2) = N3.frac (120952445549796168004225) (3427093515423484424450689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P04LogH4 = N3.frac (38786600679606494180995604) (339282258026924958020618211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37698028669658328668957579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120952445549796168004225 : Int) * (1 : Int) * (37698028669658328668957579 : Int) = (120952445549796168004225 : Int) * 3427093515423484424450689 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G028082P04LogY ^ 2) * q11EdgeS001G028082P04LogH5) = N3.frac (120952445549796168004225) (37698028669658328668957579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37698028669658328668957579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339282258026924958020618211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37698028669658328668957579 + (120952445549796168004225 : Int) * 9) * (339282258026924958020618211 : Int) = (38786600679606494180995604 : Int) * 9 * 37698028669658328668957579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082P04LogY ^ 2) * q11EdgeS001G028082P04LogH5)) = N3.frac (38786600679606494180995604) (339282258026924958020618211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339282258026924958020618211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339282258026924958020618211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38786600679606494180995604 : Int) * 339282258026924958020618211 = (38786600679606494180995604 : Int) * 339282258026924958020618211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082P04LogY ^ 2) * q11EdgeS001G028082P04LogH5)) = q11EdgeS001G028082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P04LogY ^ 2) 4 1 q11EdgeS001G028082P04LogH5 q11EdgeS001G028082P04LogH4 q11EdgeS001G028082P04LogH5_exact hBridge32
theorem q11EdgeS001G028082P04LogH3_exact : hsum (q11EdgeS001G028082P04LogY ^ 2) 3 3 = q11EdgeS001G028082P04LogH3 := by
  have hBridge1 : q11EdgeS001G028082P04LogY = N3.frac (-347782181185) (1851241074367) := rfl
  have hInt2 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347782181185 : Int) * (-347782181185 : Int) * (3427093515423484424450689 : Int) = (120952445549796168004225 : Int) * 1851241074367 * 1851241074367 := rfl
  have hBridge6 : (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) = N3.frac (120952445549796168004225) (3427093515423484424450689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P04LogY ^ 2) = (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) := pow_two q11EdgeS001G028082P04LogY
  have hBridge8 : (q11EdgeS001G028082P04LogY ^ 2) = N3.frac (120952445549796168004225) (3427093515423484424450689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P04LogH3 = N3.frac (1195591365829644511519362254457325723208321113885679) (8139264184676183795536792667948388914302199054281653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P04LogH4 = N3.frac (38786600679606494180995604) (339282258026924958020618211) := rfl
  have hInt19 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (339282258026924958020618211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1162752026382311970790970381135484130614599864897379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120952445549796168004225 : Int) * (38786600679606494180995604 : Int) * (1162752026382311970790970381135484130614599864897379 : Int) = (4691334206761791532627410474548798941960178426900 : Int) * 3427093515423484424450689 * 339282258026924958020618211 := rfl
  have hBridge23 : ((q11EdgeS001G028082P04LogY ^ 2) * q11EdgeS001G028082P04LogH4) = N3.frac (4691334206761791532627410474548798941960178426900) (1162752026382311970790970381135484130614599864897379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1162752026382311970790970381135484130614599864897379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8139264184676183795536792667948388914302199054281653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1162752026382311970790970381135484130614599864897379 + (4691334206761791532627410474548798941960178426900 : Int) * 7) * (8139264184676183795536792667948388914302199054281653 : Int) = (1195591365829644511519362254457325723208321113885679 : Int) * 7 * 1162752026382311970790970381135484130614599864897379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082P04LogY ^ 2) * q11EdgeS001G028082P04LogH4)) = N3.frac (1195591365829644511519362254457325723208321113885679) (8139264184676183795536792667948388914302199054281653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8139264184676183795536792667948388914302199054281653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8139264184676183795536792667948388914302199054281653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1195591365829644511519362254457325723208321113885679 : Int) * 8139264184676183795536792667948388914302199054281653 = (1195591365829644511519362254457325723208321113885679 : Int) * 8139264184676183795536792667948388914302199054281653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082P04LogY ^ 2) * q11EdgeS001G028082P04LogH4)) = q11EdgeS001G028082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P04LogY ^ 2) 3 2 q11EdgeS001G028082P04LogH4 q11EdgeS001G028082P04LogH3 q11EdgeS001G028082P04LogH4_exact hBridge32
theorem q11EdgeS001G028082P04LogH2_exact : hsum (q11EdgeS001G028082P04LogY ^ 2) 2 4 = q11EdgeS001G028082P04LogH2 := by
  have hBridge1 : q11EdgeS001G028082P04LogY = N3.frac (-347782181185) (1851241074367) := rfl
  have hInt2 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347782181185 : Int) * (-347782181185 : Int) * (3427093515423484424450689 : Int) = (120952445549796168004225 : Int) * 1851241074367 * 1851241074367 := rfl
  have hBridge6 : (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) = N3.frac (120952445549796168004225) (3427093515423484424450689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P04LogY ^ 2) = (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) := pow_two q11EdgeS001G028082P04LogY
  have hBridge8 : (q11EdgeS001G028082P04LogY ^ 2) = N3.frac (120952445549796168004225) (3427093515423484424450689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P04LogH2 = N3.frac (28617068005498946012237796234891694854068623374706240263831789648969210877792) (139470097538111817346659641267620145076615927104970147798070246720240079544585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P04LogH3 = N3.frac (1195591365829644511519362254457325723208321113885679) (8139264184676183795536792667948388914302199054281653) := rfl
  have hInt19 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8139264184676183795536792667948388914302199054281653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27894019507622363469331928253524029015323185420994029559614049344048015908917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120952445549796168004225 : Int) * (1195591365829644511519362254457325723208321113885679 : Int) * (27894019507622363469331928253524029015323185420994029559614049344048015908917 : Int) = (144609699575316508581173596273533167749087590742442140843548060984238993775 : Int) * 3427093515423484424450689 * 8139264184676183795536792667948388914302199054281653 := rfl
  have hBridge23 : ((q11EdgeS001G028082P04LogY ^ 2) * q11EdgeS001G028082P04LogH3) = N3.frac (144609699575316508581173596273533167749087590742442140843548060984238993775) (27894019507622363469331928253524029015323185420994029559614049344048015908917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27894019507622363469331928253524029015323185420994029559614049344048015908917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139470097538111817346659641267620145076615927104970147798070246720240079544585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27894019507622363469331928253524029015323185420994029559614049344048015908917 + (144609699575316508581173596273533167749087590742442140843548060984238993775 : Int) * 5) * (139470097538111817346659641267620145076615927104970147798070246720240079544585 : Int) = (28617068005498946012237796234891694854068623374706240263831789648969210877792 : Int) * 5 * 27894019507622363469331928253524029015323185420994029559614049344048015908917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082P04LogY ^ 2) * q11EdgeS001G028082P04LogH3)) = N3.frac (28617068005498946012237796234891694854068623374706240263831789648969210877792) (139470097538111817346659641267620145076615927104970147798070246720240079544585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139470097538111817346659641267620145076615927104970147798070246720240079544585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139470097538111817346659641267620145076615927104970147798070246720240079544585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28617068005498946012237796234891694854068623374706240263831789648969210877792 : Int) * 139470097538111817346659641267620145076615927104970147798070246720240079544585 = (28617068005498946012237796234891694854068623374706240263831789648969210877792 : Int) * 139470097538111817346659641267620145076615927104970147798070246720240079544585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082P04LogY ^ 2) * q11EdgeS001G028082P04LogH3)) = q11EdgeS001G028082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P04LogY ^ 2) 2 3 q11EdgeS001G028082P04LogH3 q11EdgeS001G028082P04LogH2 q11EdgeS001G028082P04LogH3_exact hBridge32
theorem q11EdgeS001G028082P04LogH1_exact : hsum (q11EdgeS001G028082P04LogY ^ 2) 1 5 = q11EdgeS001G028082P04LogH1 := by
  have hBridge1 : q11EdgeS001G028082P04LogY = N3.frac (-347782181185) (1851241074367) := rfl
  have hInt2 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347782181185 : Int) * (-347782181185 : Int) * (3427093515423484424450689 : Int) = (120952445549796168004225 : Int) * 1851241074367 * 1851241074367 := rfl
  have hBridge6 : (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) = N3.frac (120952445549796168004225) (3427093515423484424450689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P04LogY ^ 2) = (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) := pow_two q11EdgeS001G028082P04LogY
  have hBridge8 : (q11EdgeS001G028082P04LogY ^ 2) = N3.frac (120952445549796168004225) (3427093515423484424450689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P04LogH1 = N3.frac (32557398663168910962649258607214801333536904653900274340979498343177557954894889541861906713663565511) (95595413373668777711522100661296964405968611195797101022213459639571466707030929503605208450781893813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P04LogH2 = N3.frac (28617068005498946012237796234891694854068623374706240263831789648969210877792) (139470097538111817346659641267620145076615927104970147798070246720240079544585) := rfl
  have hInt19 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139470097538111817346659641267620145076615927104970147798070246720240079544585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (95595413373668777711522100661296964405968611195797101022213459639571466707030929503605208450781893813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120952445549796168004225 : Int) * (28617068005498946012237796234891694854068623374706240263831789648969210877792 : Int) * (95595413373668777711522100661296964405968611195797101022213459639571466707030929503605208450781893813 : Int) = (692260871945985058808558386782479864880700921967907333575011796653735719217913040660170563402934240 : Int) * 3427093515423484424450689 * 139470097538111817346659641267620145076615927104970147798070246720240079544585 := rfl
  have hBridge23 : ((q11EdgeS001G028082P04LogY ^ 2) * q11EdgeS001G028082P04LogH2) = N3.frac (692260871945985058808558386782479864880700921967907333575011796653735719217913040660170563402934240) (95595413373668777711522100661296964405968611195797101022213459639571466707030929503605208450781893813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95595413373668777711522100661296964405968611195797101022213459639571466707030929503605208450781893813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95595413373668777711522100661296964405968611195797101022213459639571466707030929503605208450781893813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 95595413373668777711522100661296964405968611195797101022213459639571466707030929503605208450781893813 + (692260871945985058808558386782479864880700921967907333575011796653735719217913040660170563402934240 : Int) * 3) * (95595413373668777711522100661296964405968611195797101022213459639571466707030929503605208450781893813 : Int) = (32557398663168910962649258607214801333536904653900274340979498343177557954894889541861906713663565511 : Int) * 3 * 95595413373668777711522100661296964405968611195797101022213459639571466707030929503605208450781893813 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082P04LogY ^ 2) * q11EdgeS001G028082P04LogH2)) = N3.frac (32557398663168910962649258607214801333536904653900274340979498343177557954894889541861906713663565511) (95595413373668777711522100661296964405968611195797101022213459639571466707030929503605208450781893813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95595413373668777711522100661296964405968611195797101022213459639571466707030929503605208450781893813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95595413373668777711522100661296964405968611195797101022213459639571466707030929503605208450781893813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32557398663168910962649258607214801333536904653900274340979498343177557954894889541861906713663565511 : Int) * 95595413373668777711522100661296964405968611195797101022213459639571466707030929503605208450781893813 = (32557398663168910962649258607214801333536904653900274340979498343177557954894889541861906713663565511 : Int) * 95595413373668777711522100661296964405968611195797101022213459639571466707030929503605208450781893813 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082P04LogY ^ 2) * q11EdgeS001G028082P04LogH2)) = q11EdgeS001G028082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P04LogY ^ 2) 1 4 q11EdgeS001G028082P04LogH2 q11EdgeS001G028082P04LogH1 q11EdgeS001G028082P04LogH2_exact hBridge32
theorem q11EdgeS001G028082P04LogH0_exact : hsum (q11EdgeS001G028082P04LogY ^ 2) 0 6 = q11EdgeS001G028082P04LogH0 := by
  have hBridge1 : q11EdgeS001G028082P04LogY = N3.frac (-347782181185) (1851241074367) := rfl
  have hInt2 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347782181185 : Int) * (-347782181185 : Int) * (3427093515423484424450689 : Int) = (120952445549796168004225 : Int) * 1851241074367 * 1851241074367 := rfl
  have hBridge6 : (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) = N3.frac (120952445549796168004225) (3427093515423484424450689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P04LogY ^ 2) = (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) := pow_two q11EdgeS001G028082P04LogY
  have hBridge8 : (q11EdgeS001G028082P04LogY ^ 2) = N3.frac (120952445549796168004225) (3427093515423484424450689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P04LogH0 = N3.frac (331552318266177652719923628808750987945313859971318506803163456963436845672321380798780753456279651137813745647531900064971132) (327614421277127708465807752309421420924728402812022027234521292434974088753815635502988573691641745177180553137501909652687157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P04LogH1 = N3.frac (32557398663168910962649258607214801333536904653900274340979498343177557954894889541861906713663565511) (95595413373668777711522100661296964405968611195797101022213459639571466707030929503605208450781893813) := rfl
  have hInt19 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95595413373668777711522100661296964405968611195797101022213459639571466707030929503605208450781893813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (327614421277127708465807752309421420924728402812022027234521292434974088753815635502988573691641745177180553137501909652687157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120952445549796168004225 : Int) * (32557398663168910962649258607214801333536904653900274340979498343177557954894889541861906713663565511 : Int) * (327614421277127708465807752309421420924728402812022027234521292434974088753815635502988573691641745177180553137501909652687157 : Int) = (3937896989049944254115876499329567020585457159296479568642164528462756918505745295792179764637905960633192510029990412283975 : Int) * 3427093515423484424450689 * 95595413373668777711522100661296964405968611195797101022213459639571466707030929503605208450781893813 := rfl
  have hBridge23 : ((q11EdgeS001G028082P04LogY ^ 2) * q11EdgeS001G028082P04LogH1) = N3.frac (3937896989049944254115876499329567020585457159296479568642164528462756918505745295792179764637905960633192510029990412283975) (327614421277127708465807752309421420924728402812022027234521292434974088753815635502988573691641745177180553137501909652687157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (327614421277127708465807752309421420924728402812022027234521292434974088753815635502988573691641745177180553137501909652687157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (327614421277127708465807752309421420924728402812022027234521292434974088753815635502988573691641745177180553137501909652687157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 327614421277127708465807752309421420924728402812022027234521292434974088753815635502988573691641745177180553137501909652687157 + (3937896989049944254115876499329567020585457159296479568642164528462756918505745295792179764637905960633192510029990412283975 : Int) * 1) * (327614421277127708465807752309421420924728402812022027234521292434974088753815635502988573691641745177180553137501909652687157 : Int) = (331552318266177652719923628808750987945313859971318506803163456963436845672321380798780753456279651137813745647531900064971132 : Int) * 1 * 327614421277127708465807752309421420924728402812022027234521292434974088753815635502988573691641745177180553137501909652687157 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082P04LogY ^ 2) * q11EdgeS001G028082P04LogH1)) = N3.frac (331552318266177652719923628808750987945313859971318506803163456963436845672321380798780753456279651137813745647531900064971132) (327614421277127708465807752309421420924728402812022027234521292434974088753815635502988573691641745177180553137501909652687157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (327614421277127708465807752309421420924728402812022027234521292434974088753815635502988573691641745177180553137501909652687157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (327614421277127708465807752309421420924728402812022027234521292434974088753815635502988573691641745177180553137501909652687157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (331552318266177652719923628808750987945313859971318506803163456963436845672321380798780753456279651137813745647531900064971132 : Int) * 327614421277127708465807752309421420924728402812022027234521292434974088753815635502988573691641745177180553137501909652687157 = (331552318266177652719923628808750987945313859971318506803163456963436845672321380798780753456279651137813745647531900064971132 : Int) * 327614421277127708465807752309421420924728402812022027234521292434974088753815635502988573691641745177180553137501909652687157 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082P04LogY ^ 2) * q11EdgeS001G028082P04LogH1)) = q11EdgeS001G028082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P04LogY ^ 2) 0 5 q11EdgeS001G028082P04LogH1 q11EdgeS001G028082P04LogH0 q11EdgeS001G028082P04LogH1_exact hBridge32
theorem q11EdgeS001G028082P04LogP0_exact : (q11EdgeS001G028082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G028082P04LogP0 := by
  have hBridge1 : q11EdgeS001G028082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G028082P04LogP1_exact : (q11EdgeS001G028082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G028082P04LogP1 := by
  have hBridge1 : q11EdgeS001G028082P04LogP1 = N3.frac (120952445549796168004225) (3427093515423484424450689) := rfl
  have hBridge2 : q11EdgeS001G028082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082P04LogY = N3.frac (-347782181185) (1851241074367) := rfl
  have hInt4 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347782181185 : Int) * (-347782181185 : Int) * (3427093515423484424450689 : Int) = (120952445549796168004225 : Int) * 1851241074367 * 1851241074367 := rfl
  have hBridge8 : (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) = N3.frac (120952445549796168004225) (3427093515423484424450689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P04LogY ^ 2) = (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) := pow_two q11EdgeS001G028082P04LogY
  have hBridge10 : (q11EdgeS001G028082P04LogY ^ 2) = N3.frac (120952445549796168004225) (3427093515423484424450689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (120952445549796168004225 : Int) * (3427093515423484424450689 : Int) = (120952445549796168004225 : Int) * 1 * 3427093515423484424450689 := rfl
  have hBridge15 : (q11EdgeS001G028082P04LogP0 * (q11EdgeS001G028082P04LogY ^ 2)) = N3.frac (120952445549796168004225) (3427093515423484424450689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120952445549796168004225 : Int) * 3427093515423484424450689 = (120952445549796168004225 : Int) * 3427093515423484424450689 := rfl
  have hBridge19 : (q11EdgeS001G028082P04LogP0 * (q11EdgeS001G028082P04LogY ^ 2)) = q11EdgeS001G028082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P04LogY ^ 2) 0 q11EdgeS001G028082P04LogP0 q11EdgeS001G028082P04LogP1 q11EdgeS001G028082P04LogP0_exact hBridge19
theorem q11EdgeS001G028082P04LogP2_exact : (q11EdgeS001G028082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G028082P04LogP2 := by
  have hBridge1 : q11EdgeS001G028082P04LogP2 = N3.frac (14629494084476406845759394512380001619617850625) (11744969963457696674656266476116001319339392574721) := rfl
  have hBridge2 : q11EdgeS001G028082P04LogP1 = N3.frac (120952445549796168004225) (3427093515423484424450689) := rfl
  have hBridge3 : q11EdgeS001G028082P04LogY = N3.frac (-347782181185) (1851241074367) := rfl
  have hInt4 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347782181185 : Int) * (-347782181185 : Int) * (3427093515423484424450689 : Int) = (120952445549796168004225 : Int) * 1851241074367 * 1851241074367 := rfl
  have hBridge8 : (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) = N3.frac (120952445549796168004225) (3427093515423484424450689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P04LogY ^ 2) = (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) := pow_two q11EdgeS001G028082P04LogY
  have hBridge10 : (q11EdgeS001G028082P04LogY ^ 2) = N3.frac (120952445549796168004225) (3427093515423484424450689) := hBridge9.trans hBridge8
  have hInt11 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11744969963457696674656266476116001319339392574721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120952445549796168004225 : Int) * (120952445549796168004225 : Int) * (11744969963457696674656266476116001319339392574721 : Int) = (14629494084476406845759394512380001619617850625 : Int) * 3427093515423484424450689 * 3427093515423484424450689 := rfl
  have hBridge15 : (q11EdgeS001G028082P04LogP1 * (q11EdgeS001G028082P04LogY ^ 2)) = N3.frac (14629494084476406845759394512380001619617850625) (11744969963457696674656266476116001319339392574721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11744969963457696674656266476116001319339392574721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11744969963457696674656266476116001319339392574721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14629494084476406845759394512380001619617850625 : Int) * 11744969963457696674656266476116001319339392574721 = (14629494084476406845759394512380001619617850625 : Int) * 11744969963457696674656266476116001319339392574721 := rfl
  have hBridge19 : (q11EdgeS001G028082P04LogP1 * (q11EdgeS001G028082P04LogY ^ 2)) = q11EdgeS001G028082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P04LogY ^ 2) 1 q11EdgeS001G028082P04LogP1 q11EdgeS001G028082P04LogP2 q11EdgeS001G028082P04LogP1_exact hBridge19
theorem q11EdgeS001G028082P04LogP3_exact : (q11EdgeS001G028082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G028082P04LogP3 := by
  have hBridge1 : q11EdgeS001G028082P04LogP3 = N3.frac (1769473086673697740294943030706338936826825890853021529864290418890625) (40251110400609471095717068186903360772472129034623419277942351145812432769) := rfl
  have hBridge2 : q11EdgeS001G028082P04LogP2 = N3.frac (14629494084476406845759394512380001619617850625) (11744969963457696674656266476116001319339392574721) := rfl
  have hBridge3 : q11EdgeS001G028082P04LogY = N3.frac (-347782181185) (1851241074367) := rfl
  have hInt4 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347782181185 : Int) * (-347782181185 : Int) * (3427093515423484424450689 : Int) = (120952445549796168004225 : Int) * 1851241074367 * 1851241074367 := rfl
  have hBridge8 : (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) = N3.frac (120952445549796168004225) (3427093515423484424450689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P04LogY ^ 2) = (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) := pow_two q11EdgeS001G028082P04LogY
  have hBridge10 : (q11EdgeS001G028082P04LogY ^ 2) = N3.frac (120952445549796168004225) (3427093515423484424450689) := hBridge9.trans hBridge8
  have hInt11 : (11744969963457696674656266476116001319339392574721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40251110400609471095717068186903360772472129034623419277942351145812432769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14629494084476406845759394512380001619617850625 : Int) * (120952445549796168004225 : Int) * (40251110400609471095717068186903360772472129034623419277942351145812432769 : Int) = (1769473086673697740294943030706338936826825890853021529864290418890625 : Int) * 11744969963457696674656266476116001319339392574721 * 3427093515423484424450689 := rfl
  have hBridge15 : (q11EdgeS001G028082P04LogP2 * (q11EdgeS001G028082P04LogY ^ 2)) = N3.frac (1769473086673697740294943030706338936826825890853021529864290418890625) (40251110400609471095717068186903360772472129034623419277942351145812432769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40251110400609471095717068186903360772472129034623419277942351145812432769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40251110400609471095717068186903360772472129034623419277942351145812432769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1769473086673697740294943030706338936826825890853021529864290418890625 : Int) * 40251110400609471095717068186903360772472129034623419277942351145812432769 = (1769473086673697740294943030706338936826825890853021529864290418890625 : Int) * 40251110400609471095717068186903360772472129034623419277942351145812432769 := rfl
  have hBridge19 : (q11EdgeS001G028082P04LogP2 * (q11EdgeS001G028082P04LogY ^ 2)) = q11EdgeS001G028082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P04LogY ^ 2) 2 q11EdgeS001G028082P04LogP2 q11EdgeS001G028082P04LogP3 q11EdgeS001G028082P04LogP2_exact hBridge19
theorem q11EdgeS001G028082P04LogP4_exact : (q11EdgeS001G028082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G028082P04LogP4 := by
  have hBridge1 : q11EdgeS001G028082P04LogP4 = N3.frac (214022097167730181319455288495257012421302748169293326076997272084633729636982063144812890625) (137944319442523488761215152469403989041801747757282974058028080287981914440160071433773749568227841) := rfl
  have hBridge2 : q11EdgeS001G028082P04LogP3 = N3.frac (1769473086673697740294943030706338936826825890853021529864290418890625) (40251110400609471095717068186903360772472129034623419277942351145812432769) := rfl
  have hBridge3 : q11EdgeS001G028082P04LogY = N3.frac (-347782181185) (1851241074367) := rfl
  have hInt4 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347782181185 : Int) * (-347782181185 : Int) * (3427093515423484424450689 : Int) = (120952445549796168004225 : Int) * 1851241074367 * 1851241074367 := rfl
  have hBridge8 : (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) = N3.frac (120952445549796168004225) (3427093515423484424450689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P04LogY ^ 2) = (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) := pow_two q11EdgeS001G028082P04LogY
  have hBridge10 : (q11EdgeS001G028082P04LogY ^ 2) = N3.frac (120952445549796168004225) (3427093515423484424450689) := hBridge9.trans hBridge8
  have hInt11 : (40251110400609471095717068186903360772472129034623419277942351145812432769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (137944319442523488761215152469403989041801747757282974058028080287981914440160071433773749568227841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1769473086673697740294943030706338936826825890853021529864290418890625 : Int) * (120952445549796168004225 : Int) * (137944319442523488761215152469403989041801747757282974058028080287981914440160071433773749568227841 : Int) = (214022097167730181319455288495257012421302748169293326076997272084633729636982063144812890625 : Int) * 40251110400609471095717068186903360772472129034623419277942351145812432769 * 3427093515423484424450689 := rfl
  have hBridge15 : (q11EdgeS001G028082P04LogP3 * (q11EdgeS001G028082P04LogY ^ 2)) = N3.frac (214022097167730181319455288495257012421302748169293326076997272084633729636982063144812890625) (137944319442523488761215152469403989041801747757282974058028080287981914440160071433773749568227841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (137944319442523488761215152469403989041801747757282974058028080287981914440160071433773749568227841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (137944319442523488761215152469403989041801747757282974058028080287981914440160071433773749568227841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (214022097167730181319455288495257012421302748169293326076997272084633729636982063144812890625 : Int) * 137944319442523488761215152469403989041801747757282974058028080287981914440160071433773749568227841 = (214022097167730181319455288495257012421302748169293326076997272084633729636982063144812890625 : Int) * 137944319442523488761215152469403989041801747757282974058028080287981914440160071433773749568227841 := rfl
  have hBridge19 : (q11EdgeS001G028082P04LogP3 * (q11EdgeS001G028082P04LogY ^ 2)) = q11EdgeS001G028082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P04LogY ^ 2) 3 q11EdgeS001G028082P04LogP3 q11EdgeS001G028082P04LogP4 q11EdgeS001G028082P04LogP3_exact hBridge19
theorem q11EdgeS001G028082P04LogP5_exact : (q11EdgeS001G028082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G028082P04LogP5 := by
  have hBridge1 : q11EdgeS001G028082P04LogP5 = N3.frac (25886496054133069421927393519597068033853427674548415100021568373089533970322252671027855098079733684414959462890625) (472748082650977934294094880677375787770170855428603213902628127611795221866977829008641520478559516850188388365803621432449) := rfl
  have hBridge2 : q11EdgeS001G028082P04LogP4 = N3.frac (214022097167730181319455288495257012421302748169293326076997272084633729636982063144812890625) (137944319442523488761215152469403989041801747757282974058028080287981914440160071433773749568227841) := rfl
  have hBridge3 : q11EdgeS001G028082P04LogY = N3.frac (-347782181185) (1851241074367) := rfl
  have hInt4 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347782181185 : Int) * (-347782181185 : Int) * (3427093515423484424450689 : Int) = (120952445549796168004225 : Int) * 1851241074367 * 1851241074367 := rfl
  have hBridge8 : (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) = N3.frac (120952445549796168004225) (3427093515423484424450689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P04LogY ^ 2) = (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) := pow_two q11EdgeS001G028082P04LogY
  have hBridge10 : (q11EdgeS001G028082P04LogY ^ 2) = N3.frac (120952445549796168004225) (3427093515423484424450689) := hBridge9.trans hBridge8
  have hInt11 : (137944319442523488761215152469403989041801747757282974058028080287981914440160071433773749568227841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (472748082650977934294094880677375787770170855428603213902628127611795221866977829008641520478559516850188388365803621432449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214022097167730181319455288495257012421302748169293326076997272084633729636982063144812890625 : Int) * (120952445549796168004225 : Int) * (472748082650977934294094880677375787770170855428603213902628127611795221866977829008641520478559516850188388365803621432449 : Int) = (25886496054133069421927393519597068033853427674548415100021568373089533970322252671027855098079733684414959462890625 : Int) * 137944319442523488761215152469403989041801747757282974058028080287981914440160071433773749568227841 * 3427093515423484424450689 := rfl
  have hBridge15 : (q11EdgeS001G028082P04LogP4 * (q11EdgeS001G028082P04LogY ^ 2)) = N3.frac (25886496054133069421927393519597068033853427674548415100021568373089533970322252671027855098079733684414959462890625) (472748082650977934294094880677375787770170855428603213902628127611795221866977829008641520478559516850188388365803621432449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (472748082650977934294094880677375787770170855428603213902628127611795221866977829008641520478559516850188388365803621432449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (472748082650977934294094880677375787770170855428603213902628127611795221866977829008641520478559516850188388365803621432449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25886496054133069421927393519597068033853427674548415100021568373089533970322252671027855098079733684414959462890625 : Int) * 472748082650977934294094880677375787770170855428603213902628127611795221866977829008641520478559516850188388365803621432449 = (25886496054133069421927393519597068033853427674548415100021568373089533970322252671027855098079733684414959462890625 : Int) * 472748082650977934294094880677375787770170855428603213902628127611795221866977829008641520478559516850188388365803621432449 := rfl
  have hBridge19 : (q11EdgeS001G028082P04LogP4 * (q11EdgeS001G028082P04LogY ^ 2)) = q11EdgeS001G028082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P04LogY ^ 2) 4 q11EdgeS001G028082P04LogP4 q11EdgeS001G028082P04LogP5 q11EdgeS001G028082P04LogP4_exact hBridge19
theorem q11EdgeS001G028082P04LogP6_exact : (q11EdgeS001G028082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G028082P04LogP6 := by
  have hBridge1 : q11EdgeS001G028082P04LogP6 = N3.frac (3131035004462543435555707434754789143136058995535501498797428731850013400293245122633903261901949465797442167553760770717382031855712890625) (1620151888482051936719004812527264580859247392074371485380974535421340860946747073787815921078312432839236471862728872802936180951865388014145007361) := rfl
  have hBridge2 : q11EdgeS001G028082P04LogP5 = N3.frac (25886496054133069421927393519597068033853427674548415100021568373089533970322252671027855098079733684414959462890625) (472748082650977934294094880677375787770170855428603213902628127611795221866977829008641520478559516850188388365803621432449) := rfl
  have hBridge3 : q11EdgeS001G028082P04LogY = N3.frac (-347782181185) (1851241074367) := rfl
  have hInt4 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347782181185 : Int) * (-347782181185 : Int) * (3427093515423484424450689 : Int) = (120952445549796168004225 : Int) * 1851241074367 * 1851241074367 := rfl
  have hBridge8 : (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) = N3.frac (120952445549796168004225) (3427093515423484424450689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P04LogY ^ 2) = (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) := pow_two q11EdgeS001G028082P04LogY
  have hBridge10 : (q11EdgeS001G028082P04LogY ^ 2) = N3.frac (120952445549796168004225) (3427093515423484424450689) := hBridge9.trans hBridge8
  have hInt11 : (472748082650977934294094880677375787770170855428603213902628127611795221866977829008641520478559516850188388365803621432449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1620151888482051936719004812527264580859247392074371485380974535421340860946747073787815921078312432839236471862728872802936180951865388014145007361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25886496054133069421927393519597068033853427674548415100021568373089533970322252671027855098079733684414959462890625 : Int) * (120952445549796168004225 : Int) * (1620151888482051936719004812527264580859247392074371485380974535421340860946747073787815921078312432839236471862728872802936180951865388014145007361 : Int) = (3131035004462543435555707434754789143136058995535501498797428731850013400293245122633903261901949465797442167553760770717382031855712890625 : Int) * 472748082650977934294094880677375787770170855428603213902628127611795221866977829008641520478559516850188388365803621432449 * 3427093515423484424450689 := rfl
  have hBridge15 : (q11EdgeS001G028082P04LogP5 * (q11EdgeS001G028082P04LogY ^ 2)) = N3.frac (3131035004462543435555707434754789143136058995535501498797428731850013400293245122633903261901949465797442167553760770717382031855712890625) (1620151888482051936719004812527264580859247392074371485380974535421340860946747073787815921078312432839236471862728872802936180951865388014145007361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1620151888482051936719004812527264580859247392074371485380974535421340860946747073787815921078312432839236471862728872802936180951865388014145007361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1620151888482051936719004812527264580859247392074371485380974535421340860946747073787815921078312432839236471862728872802936180951865388014145007361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3131035004462543435555707434754789143136058995535501498797428731850013400293245122633903261901949465797442167553760770717382031855712890625 : Int) * 1620151888482051936719004812527264580859247392074371485380974535421340860946747073787815921078312432839236471862728872802936180951865388014145007361 = (3131035004462543435555707434754789143136058995535501498797428731850013400293245122633903261901949465797442167553760770717382031855712890625 : Int) * 1620151888482051936719004812527264580859247392074371485380974535421340860946747073787815921078312432839236471862728872802936180951865388014145007361 := rfl
  have hBridge19 : (q11EdgeS001G028082P04LogP5 * (q11EdgeS001G028082P04LogY ^ 2)) = q11EdgeS001G028082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P04LogY ^ 2) 5 q11EdgeS001G028082P04LogP5 q11EdgeS001G028082P04LogP6 q11EdgeS001G028082P04LogP5_exact hBridge19
def q11EdgeS001G028082P04LogPositive : QI := ⟨((1106163074679 : Rat) / 1099511627776), ((1106163076337 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G028082P04LogPositive_exact : logPos q11EdgeS001G028082P04LogArgument q11EdgeS001G028082P04LogK = q11EdgeS001G028082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G028082P04LogArgument q11EdgeS001G028082P04LogK q11EdgeS001G028082P04LogDown q11EdgeS001G028082P04LogUp q11EdgeS001G028082P04LogY q11EdgeS001G028082P04LogH0 q11EdgeS001G028082P04LogP6 q11EdgeS001G028082P04LogPositive
    q11EdgeS001G028082P04LogDown_exact q11EdgeS001G028082P04LogUp_exact q11EdgeS001G028082P04LogY_exact q11EdgeS001G028082P04LogH0_exact q11EdgeS001G028082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P04LogDown = N3.frac (751729446591) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G028082P04LogUp = N3.frac (11745772603) (17179869184) := rfl
  have hBridge6 : q11EdgeS001G028082P04LogY = N3.frac (-347782181185) (1851241074367) := rfl
  have hBridge7 : q11EdgeS001G028082P04LogH0 = N3.frac (331552318266177652719923628808750987945313859971318506803163456963436845672321380798780753456279651137813745647531900064971132) (327614421277127708465807752309421420924728402812022027234521292434974088753815635502988573691641745177180553137501909652687157) := rfl
  have hBridge8 : q11EdgeS001G028082P04LogP6 = N3.frac (3131035004462543435555707434754789143136058995535501498797428731850013400293245122633903261901949465797442167553760770717382031855712890625) (1620151888482051936719004812527264580859247392074371485380974535421340860946747073787815921078312432839236471862728872802936180951865388014145007361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (751729446591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751729446590 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G028082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1851241074367 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1851241074366 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-347782181185 : Int) * 1 < (0 : Int) * 1851241074367 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347782181184 rfl
  have hBridge16 : q11EdgeS001G028082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G028082P04LogY) = N3.frac (347782181185) (1851241074367) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-347782181185) (1851241074367))
  have hInt18 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (327614421277127708465807752309421420924728402812022027234521292434974088753815635502988573691641745177180553137501909652687157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (606493273223192843264106704669770736688857943059407601641304531278258821550420469239195435600239815709870567962208367903954740353222804619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-347782181185 : Int) * (331552318266177652719923628808750987945313859971318506803163456963436845672321380798780753456279651137813745647531900064971132 : Int) * (606493273223192843264106704669770736688857943059407601641304531278258821550420469239195435600239815709870567962208367903954740353222804619 : Int) = (-115307988423554581475638487533727721803144895720236811836361448520828942981916157596510948025622664608039731493573444416463103501018551420 : Int) * 1851241074367 * 327614421277127708465807752309421420924728402812022027234521292434974088753815635502988573691641745177180553137501909652687157 := rfl
  have hBridge22 : (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogH0) = N3.frac (-115307988423554581475638487533727721803144895720236811836361448520828942981916157596510948025622664608039731493573444416463103501018551420) (606493273223192843264106704669770736688857943059407601641304531278258821550420469239195435600239815709870567962208367903954740353222804619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (606493273223192843264106704669770736688857943059407601641304531278258821550420469239195435600239815709870567962208367903954740353222804619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (606493273223192843264106704669770736688857943059407601641304531278258821550420469239195435600239815709870567962208367903954740353222804619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-115307988423554581475638487533727721803144895720236811836361448520828942981916157596510948025622664608039731493573444416463103501018551420 : Int) * (606493273223192843264106704669770736688857943059407601641304531278258821550420469239195435600239815709870567962208367903954740353222804619 : Int) = (-230615976847109162951276975067455443606289791440473623672722897041657885963832315193021896051245329216079462987146888832926207002037102840 : Int) * 1 * 606493273223192843264106704669770736688857943059407601641304531278258821550420469239195435600239815709870567962208367903954740353222804619 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogH0)) = N3.frac (-230615976847109162951276975067455443606289791440473623672722897041657885963832315193021896051245329216079462987146888832926207002037102840) (606493273223192843264106704669770736688857943059407601641304531278258821550420469239195435600239815709870567962208367903954740353222804619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1620151888482051936719004812527264580859247392074371485380974535421340860946747073787815921078312432839236471862728872802936180951865388014145007361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2999291722671237800128383566130016703149539086110802349362944933254871752438772805652769769931442789312601658363128764232138462297467201620067128019906763415487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (347782181185 : Int) * (3131035004462543435555707434754789143136058995535501498797428731850013400293245122633903261901949465797442167553760770717382031855712890625 : Int) * (2999291722671237800128383566130016703149539086110802349362944933254871752438772805652769769931442789312601658363128764232138462297467201620067128019906763415487 : Int) = (1088918183218569564650367414234741643824615768692176888354606418832386140625463307371481688654546296818679992425741156589777800231706982304683837890625 : Int) * 1851241074367 * 1620151888482051936719004812527264580859247392074371485380974535421340860946747073787815921078312432839236471862728872802936180951865388014145007361 := rfl
  have hBridge32 : ((-q11EdgeS001G028082P04LogY) * q11EdgeS001G028082P04LogP6) = N3.frac (1088918183218569564650367414234741643824615768692176888354606418832386140625463307371481688654546296818679992425741156589777800231706982304683837890625) (2999291722671237800128383566130016703149539086110802349362944933254871752438772805652769769931442789312601658363128764232138462297467201620067128019906763415487) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1851241074367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-347782181185 : Int) * (-347782181185 : Int) * (3427093515423484424450689 : Int) = (120952445549796168004225 : Int) * 1851241074367 * 1851241074367 := rfl
  have hBridge37 : (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) = N3.frac (120952445549796168004225) (3427093515423484424450689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G028082P04LogY ^ 2) = (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogY) := pow_two q11EdgeS001G028082P04LogY
  have hBridge39 : (q11EdgeS001G028082P04LogY ^ 2) = N3.frac (120952445549796168004225) (3427093515423484424450689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3427093515423484424450689 - (120952445549796168004225 : Int) * 1) * (3427093515423484424450689 : Int) = (3306141069873688256446464 : Int) * 1 * 3427093515423484424450689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G028082P04LogY ^ 2)) = N3.frac (3306141069873688256446464) (3427093515423484424450689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2999291722671237800128383566130016703149539086110802349362944933254871752438772805652769769931442789312601658363128764232138462297467201620067128019906763415487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3427093515423484424450689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2893437690050969571213886661798559046403064223530705644567798156069344885564170496882501928566058805654453769326632630090114243457883795423160321868779394957312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3306141069873688256446464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1088918183218569564650367414234741643824615768692176888354606418832386140625463307371481688654546296818679992425741156589777800231706982304683837890625 : Int) * 3427093515423484424450689 * (2893437690050969571213886661798559046403064223530705644567798156069344885564170496882501928566058805654453769326632630090114243457883795423160321868779394957312 : Int) = (1088918183218569564650367414234741643824615768692176888354606418832386140625463307371481688654546296818679992425741156589777800231706982304683837890625 : Int) * 2999291722671237800128383566130016703149539086110802349362944933254871752438772805652769769931442789312601658363128764232138462297467201620067128019906763415487 * (3306141069873688256446464 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G028082P04LogY) * q11EdgeS001G028082P04LogP6) / ((1 : Rat) - (q11EdgeS001G028082P04LogY ^ 2))) = N3.frac (1088918183218569564650367414234741643824615768692176888354606418832386140625463307371481688654546296818679992425741156589777800231706982304683837890625) (2893437690050969571213886661798559046403064223530705644567798156069344885564170496882501928566058805654453769326632630090114243457883795423160321868779394957312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2893437690050969571213886661798559046403064223530705644567798156069344885564170496882501928566058805654453769326632630090114243457883795423160321868779394957312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1446718845025484785606943330899279523201532111765352822283899078034672442782085248441250964283029402827226884663316315045057121728941897711580160934389697478656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1088918183218569564650367414234741643824615768692176888354606418832386140625463307371481688654546296818679992425741156589777800231706982304683837890625 : Int) * (1446718845025484785606943330899279523201532111765352822283899078034672442782085248441250964283029402827226884663316315045057121728941897711580160934389697478656 : Int) = (1088918183218569564650367414234741643824615768692176888354606418832386140625463307371481688654546296818679992425741156589777800231706982304683837890625 : Int) * 1 * 2893437690050969571213886661798559046403064223530705644567798156069344885564170496882501928566058805654453769326632630090114243457883795423160321868779394957312 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G028082P04LogY) * q11EdgeS001G028082P04LogP6) / ((1 : Rat) - (q11EdgeS001G028082P04LogY ^ 2)))) = N3.frac (1088918183218569564650367414234741643824615768692176888354606418832386140625463307371481688654546296818679992425741156589777800231706982304683837890625) (1446718845025484785606943330899279523201532111765352822283899078034672442782085248441250964283029402827226884663316315045057121728941897711580160934389697478656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G028082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G028082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G028082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G028082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((11745772603 : Int) * 1099511627776 - (751729446591 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G028082P04LogUp - q11EdgeS001G028082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (751729446591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (751729446591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (751729446591 : Int) = (1 : Int) * 1099511627776 * (751729446591 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G028082P04LogUp - q11EdgeS001G028082P04LogDown) / q11EdgeS001G028082P04LogDown) = N3.frac (1) (751729446591) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (606493273223192843264106704669770736688857943059407601641304531278258821550420469239195435600239815709870567962208367903954740353222804619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1446718845025484785606943330899279523201532111765352822283899078034672442782085248441250964283029402827226884663316315045057121728941897711580160934389697478656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (334192053200886985475203909437733569859553917817796501947580687026009334282661692389928972749379792053089410357226068775408195119385578371375017175844020117569536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-230615976847109162951276975067455443606289791440473623672722897041657885963832315193021896051245329216079462987146888832926207002037102840 : Int) * 1446718845025484785606943330899279523201532111765352822283899078034672442782085248441250964283029402827226884663316315045057121728941897711580160934389697478656 - (1088918183218569564650367414234741643824615768692176888354606418832386140625463307371481688654546296818679992425741156589777800231706982304683837890625 : Int) * 606493273223192843264106704669770736688857943059407601641304531278258821550420469239195435600239815709870567962208367903954740353222804619) * (334192053200886985475203909437733569859553917817796501947580687026009334282661692389928972749379792053089410357226068775408195119385578371375017175844020117569536 : Int) = (-127074825655417968370102730762933577035206602802719012855244440958644905956907341672848129617422461082011700208254620940996112088770164205075794057470256573127335 : Int) * 606493273223192843264106704669770736688857943059407601641304531278258821550420469239195435600239815709870567962208367903954740353222804619 * 1446718845025484785606943330899279523201532111765352822283899078034672442782085248441250964283029402827226884663316315045057121728941897711580160934389697478656 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082P04LogY) * q11EdgeS001G028082P04LogP6) / ((1 : Rat) - (q11EdgeS001G028082P04LogY ^ 2))))) = N3.frac (-127074825655417968370102730762933577035206602802719012855244440958644905956907341672848129617422461082011700208254620940996112088770164205075794057470256573127335) (334192053200886985475203909437733569859553917817796501947580687026009334282661692389928972749379792053089410357226068775408195119385578371375017175844020117569536) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G028082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (334192053200886985475203909437733569859553917817796501947580687026009334282661692389928972749379792053089410357226068775408195119385578371375017175844020117569536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (159355188942378514039613680571429047517563780697725535367765754235272090092974516100849615454378028894943909815419229877189729270642079530417927349016199168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-127074825655417968370102730762933577035206602802719012855244440958644905956907341672848129617422461082011700208254620940996112088770164205075794057470256573127335 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 334192053200886985475203909437733569859553917817796501947580687026009334282661692389928972749379792053089410357226068775408195119385578371375017175844020117569536) * (159355188942378514039613680571429047517563780697725535367765754235272090092974516100849615454378028894943909815419229877189729270642079530417927349016199168000000000000000000000 : Int) = (160319201101327014856396076880488451836737883627141758401192180888554396290400350903814172874860641413101114109860419556527350744029292082644992623557858758987993407411696008237 : Int) * 334192053200886985475203909437733569859553917817796501947580687026009334282661692389928972749379792053089410357226068775408195119385578371375017175844020117569536 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082P04LogY) * q11EdgeS001G028082P04LogP6) / ((1 : Rat) - (q11EdgeS001G028082P04LogY ^ 2))))) + ((q11EdgeS001G028082P04LogK : Rat) * L2.lo)) = N3.frac (160319201101327014856396076880488451836737883627141758401192180888554396290400350903814172874860641413101114109860419556527350744029292082644992623557858758987993407411696008237) (159355188942378514039613680571429047517563780697725535367765754235272090092974516100849615454378028894943909815419229877189729270642079530417927349016199168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (606493273223192843264106704669770736688857943059407601641304531278258821550420469239195435600239815709870567962208367903954740353222804619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1446718845025484785606943330899279523201532111765352822283899078034672442782085248441250964283029402827226884663316315045057121728941897711580160934389697478656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (334192053200886985475203909437733569859553917817796501947580687026009334282661692389928972749379792053089410357226068775408195119385578371375017175844020117569536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-230615976847109162951276975067455443606289791440473623672722897041657885963832315193021896051245329216079462987146888832926207002037102840 : Int) * 1446718845025484785606943330899279523201532111765352822283899078034672442782085248441250964283029402827226884663316315045057121728941897711580160934389697478656 + (1088918183218569564650367414234741643824615768692176888354606418832386140625463307371481688654546296818679992425741156589777800231706982304683837890625 : Int) * 606493273223192843264106704669770736688857943059407601641304531278258821550420469239195435600239815709870567962208367903954740353222804619) * (334192053200886985475203909437733569859553917817796501947580687026009334282661692389928972749379792053089410357226068775408195119385578371375017175844020117569536 : Int) = (-127074825152337767723123591894463831658755963355746527719458718538816740456344944703884081611797920923611311078024464440303697744292820498027168232706323467658585 : Int) * 606493273223192843264106704669770736688857943059407601641304531278258821550420469239195435600239815709870567962208367903954740353222804619 * 1446718845025484785606943330899279523201532111765352822283899078034672442782085248441250964283029402827226884663316315045057121728941897711580160934389697478656 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P04LogY) * q11EdgeS001G028082P04LogP6) / ((1 : Rat) - (q11EdgeS001G028082P04LogY ^ 2))))) = N3.frac (-127074825152337767723123591894463831658755963355746527719458718538816740456344944703884081611797920923611311078024464440303697744292820498027168232706323467658585) (334192053200886985475203909437733569859553917817796501947580687026009334282661692389928972749379792053089410357226068775408195119385578371375017175844020117569536) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (334192053200886985475203909437733569859553917817796501947580687026009334282661692389928972749379792053089410357226068775408195119385578371375017175844020117569536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (751729446591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (334192053200886985475203909437733569859553917817796501947580687026009334282661692389928972749379792053089410357226068775408195119385578371375017175844020117569536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-127074825152337767723123591894463831658755963355746527719458718538816740456344944703884081611797920923611311078024464440303697744292820498027168232706323467658585 : Int) * 751729446591 + (1 : Int) * 334192053200886985475203909437733569859553917817796501947580687026009334282661692389928972749379792053089410357226068775408195119385578371375017175844020117569536) * (334192053200886985475203909437733569859553917817796501947580687026009334282661692389928972749379792053089410357226068775408195119385578371375017175844020117569536 : Int) = (-127074825151893203452405707176294983925471953406921529798514934289782807846703689328629458733004309250479705038433047076883430172395643464831432606630162999993689 : Int) * 334192053200886985475203909437733569859553917817796501947580687026009334282661692389928972749379792053089410357226068775408195119385578371375017175844020117569536 * 751729446591 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P04LogY) * q11EdgeS001G028082P04LogP6) / ((1 : Rat) - (q11EdgeS001G028082P04LogY ^ 2))))) + ((q11EdgeS001G028082P04LogUp - q11EdgeS001G028082P04LogDown) / q11EdgeS001G028082P04LogDown)) = N3.frac (-127074825151893203452405707176294983925471953406921529798514934289782807846703689328629458733004309250479705038433047076883430172395643464831432606630162999993689) (334192053200886985475203909437733569859553917817796501947580687026009334282661692389928972749379792053089410357226068775408195119385578371375017175844020117569536) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G028082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (334192053200886985475203909437733569859553917817796501947580687026009334282661692389928972749379792053089410357226068775408195119385578371375017175844020117569536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (159355188942378514039613680571429047517563780697725535367765754235272090092974516100849615454378028894943909815419229877189729270642079530417927349016199168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-127074825151893203452405707176294983925471953406921529798514934289782807846703689328629458733004309250479705038433047076883430172395643464831432606630162999993689 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 334192053200886985475203909437733569859553917817796501947580687026009334282661692389928972749379792053089410357226068775408195119385578371375017175844020117569536) * (159355188942378514039613680571429047517563780697725535367765754235272090092974516100849615454378028894943909815419229877189729270642079530417927349016199168000000000000000000000 : Int) = (160319201341426332844966007764392130292417327565717956119072722930570278360035176475957102692529305971660461794396558781637815191570039190053124147204625769617836181970568250323 : Int) * 334192053200886985475203909437733569859553917817796501947580687026009334282661692389928972749379792053089410357226068775408195119385578371375017175844020117569536 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P04LogY) * q11EdgeS001G028082P04LogP6) / ((1 : Rat) - (q11EdgeS001G028082P04LogY ^ 2))))) + ((q11EdgeS001G028082P04LogUp - q11EdgeS001G028082P04LogDown) / q11EdgeS001G028082P04LogDown)) + ((q11EdgeS001G028082P04LogK : Rat) * L2.hi)) = N3.frac (160319201341426332844966007764392130292417327565717956119072722930570278360035176475957102692529305971660461794396558781637815191570039190053124147204625769617836181970568250323) (159355188942378514039613680571429047517563780697725535367765754235272090092974516100849615454378028894943909815419229877189729270642079530417927349016199168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (159355188942378514039613680571429047517563780697725535367765754235272090092974516100849615454378028894943909815419229877189729270642079530417927349016199168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1106163074679 : Int) * 159355188942378514039613680571429047517563780697725535367765754235272090092974516100849615454378028894943909815419229877189729270642079530417927349016199168000000000000000000000 ≤ (160319201101327014856396076880488451836737883627141758401192180888554396290400350903814172874860641413101114109860419556527350744029292082644992623557858758987993407411696008237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113558764952747669602577010061103512640143729538612336247840783379680118066312949447493295259582868341928514417200964579484828928401936813411671158866234751190620997545373990912 rfl
  have hInt115 : (160319201101327014856396076880488451836737883627141758401192180888554396290400350903814172874860641413101114109860419556527350744029292082644992623557858758987993407411696008237 : Int) * 1099511627776 < ((1106163074679 : Int)+1) * 159355188942378514039613680571429047517563780697725535367765754235272090092974516100849615454378028894943909815419229877189729270642079530417927349016199168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45796423989630844437036670510325534877420051159113199119924970855591972026661566653356320194795160553015395398218265297704900342240142717006256190149964416809379002454626009087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082P04LogY) * q11EdgeS001G028082P04LogP6) / ((1 : Rat) - (q11EdgeS001G028082P04LogY ^ 2))))) + ((q11EdgeS001G028082P04LogK : Rat) * L2.lo))) = N3.frac (1106163074679) 1099511627776 := root129_rdn_cert (1106163074679 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (159355188942378514039613680571429047517563780697725535367765754235272090092974516100849615454378028894943909815419229877189729270642079530417927349016199168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1106163076337 : Int)-1) * 159355188942378514039613680571429047517563780697725535367765754235272090092974516100849615454378028894943909815419229877189729270642079530417927349016199168000000000000000000000 < (160319201341426332844966007764392130292417327565717956119072722930570278360035176475957102692529305971660461794396558781637815191570039190053124147204625769617836181970568250323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54002636951512774531456279201379053003410826003051433194071494362465680732243054694280741564897835544936933167307116203006839627954354854461885336460137433368440236345967771647 rfl
  have hInt119 : (160319201341426332844966007764392130292417327565717956119072722930570278360035176475957102692529305971660461794396558781637815191570039190053124147204625769617836181970568250323 : Int) * 1099511627776 ≤ (1106163076337 : Int) * 159355188942378514039613680571429047517563780697725535367765754235272090092974516100849615454378028894943909815419229877189729270642079530417927349016199168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105352551990865739508157401370049994514152954694674102173694259872806409360731461406568873889480193350006976648112113674182889642687724675956042012556061734631559763654032228352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P04LogY) * q11EdgeS001G028082P04LogP6) / ((1 : Rat) - (q11EdgeS001G028082P04LogY ^ 2))))) + ((q11EdgeS001G028082P04LogUp - q11EdgeS001G028082P04LogDown) / q11EdgeS001G028082P04LogDown)) + ((q11EdgeS001G028082P04LogK : Rat) * L2.hi))) = N3.frac (1106163076337) 1099511627776 := root129_rup_cert (1106163076337 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G028082P04LogPositive.lo = N3.frac (1106163074679) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G028082P04LogPositive.hi = N3.frac (1106163076337) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1106163074679 : Int) * 1099511627776 = (1106163074679 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082P04LogY) * q11EdgeS001G028082P04LogP6) / ((1 : Rat) - (q11EdgeS001G028082P04LogY ^ 2))))) + ((q11EdgeS001G028082P04LogK : Rat) * L2.lo))) = q11EdgeS001G028082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1106163076337 : Int) * 1099511627776 = (1106163076337 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G028082P04LogY * q11EdgeS001G028082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P04LogY) * q11EdgeS001G028082P04LogP6) / ((1 : Rat) - (q11EdgeS001G028082P04LogY ^ 2))))) + ((q11EdgeS001G028082P04LogUp - q11EdgeS001G028082P04LogDown) / q11EdgeS001G028082P04LogDown)) + ((q11EdgeS001G028082P04LogK : Rat) * L2.hi))) = q11EdgeS001G028082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G028082P04LogValue : QI := ⟨((1106163074679 : Rat) / 1099511627776), ((1106163076337 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G028082P04LogValue_exact : logI q11EdgeS001G028082P04LogArgument = q11EdgeS001G028082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G028082P04LogArgument q11EdgeS001G028082P04LogK q11EdgeS001G028082P04LogPositive q11EdgeS001G028082P04LogValue q11EdgeS001G028082P04LogK_exact q11EdgeS001G028082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P04LogArgument = N3.frac (68748057582934574214493411096431229810699561) (25138462063112790426880581496135014025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25138462063112790426880581496135014025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25138462063112790426880581496135014024999999 rfl
  have hInt7 : (0 : Int) * 25138462063112790426880581496135014025000000 < (68748057582934574214493411096431229810699561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68748057582934574214493411096431229810699560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G028082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082P04LogPositive.lo = N3.frac (1106163074679) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G028082P04LogPositive.hi = N3.frac (1106163076337) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G028082P04LogValue.lo = N3.frac (1106163074679) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G028082P04LogValue.hi = N3.frac (1106163076337) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1106163074679 : Int) * 1099511627776 = (1106163074679 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G028082P04LogPositive.lo = q11EdgeS001G028082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1106163076337 : Int) * 1099511627776 = (1106163076337 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G028082P04LogPositive.hi = q11EdgeS001G028082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G028082P04AtanMagnitude : Rat := ((8269552855853680945331 : Rat) / 602123863650000000000)
def q11EdgeS001G028082P04AtanReduced : Rat := ((602123863650000000000 : Rat) / 8269552855853680945331)
def q11EdgeS001G028082P04AtanRatio : Rat := ((602123863650000000000 : Rat) / 8269552855853680945331)
def q11EdgeS001G028082P04AtanDown : Rat := ((5003612355 : Rat) / 68719476736)
def q11EdgeS001G028082P04AtanUp : Rat := ((80057797681 : Rat) / 1099511627776)
def q11EdgeS001G028082P04AtanIndex : Nat := 0
theorem q11EdgeS001G028082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G028082P04AtanArgument = q11EdgeS001G028082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G028082P04AtanArgument = N3.frac (8269552855853680945331) (602123863650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt5 : (0 : Int) * 602123863650000000000 ≤ (8269552855853680945331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8269552855853680945331 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G028082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G028082P04AtanMagnitude = N3.frac (8269552855853680945331) (602123863650000000000) := rfl
  have hInt8 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8269552855853680945331 : Int) * 602123863650000000000 = (8269552855853680945331 : Int) * 602123863650000000000 := rfl
  have hBridge11 : q11EdgeS001G028082P04AtanArgument = q11EdgeS001G028082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G028082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G028082P04AtanMagnitude = q11EdgeS001G028082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G028082P04AtanMagnitude = N3.frac (8269552855853680945331) (602123863650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt5 : (1 : Int) * 602123863650000000000 < (8269552855853680945331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7667428992203680945330 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G028082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8269552855853680945331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8269552855853680945331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 602123863650000000000 * (8269552855853680945331 : Int) = (602123863650000000000 : Int) * 1 * (8269552855853680945331 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G028082P04AtanMagnitude) = N3.frac (602123863650000000000) (8269552855853680945331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G028082P04AtanReduced = N3.frac (602123863650000000000) (8269552855853680945331) := rfl
  have hInt14 : (8269552855853680945331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8269552855853680945331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (602123863650000000000 : Int) * 8269552855853680945331 = (602123863650000000000 : Int) * 8269552855853680945331 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G028082P04AtanMagnitude) = q11EdgeS001G028082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G028082P04AtanIndex_exact : atIdx q11EdgeS001G028082P04AtanReduced = q11EdgeS001G028082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G028082P04AtanReduced = N3.frac (602123863650000000000) (8269552855853680945331) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8269552855853680945331 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8269552855853680945330 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (602123863650000000000 : Int) * 8 < (1 : Int) * 8269552855853680945331 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3452561946653680945330 rfl
  have hBridge13 : q11EdgeS001G028082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G028082P04AtanIndex]
theorem q11EdgeS001G028082P04AtanRatio_exact : (q11EdgeS001G028082P04AtanReduced - (q11EdgeS001G028082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G028082P04AtanReduced * ((q11EdgeS001G028082P04AtanIndex : Rat) / 4)) = q11EdgeS001G028082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G028082P04AtanReduced = N3.frac (602123863650000000000) (8269552855853680945331) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G028082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G028082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G028082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G028082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8269552855853680945331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8269552855853680945331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((602123863650000000000 : Int) * 1 - (0 : Int) * 8269552855853680945331) * (8269552855853680945331 : Int) = (602123863650000000000 : Int) * 8269552855853680945331 * 1 := rfl
  have hBridge16 : (q11EdgeS001G028082P04AtanReduced - ((q11EdgeS001G028082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (602123863650000000000) (8269552855853680945331) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8269552855853680945331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (602123863650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8269552855853680945331 * 1 := rfl
  have hBridge22 : (q11EdgeS001G028082P04AtanReduced * ((q11EdgeS001G028082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G028082P04AtanReduced * ((q11EdgeS001G028082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8269552855853680945331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8269552855853680945331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (602123863650000000000 : Int) * 1 * (8269552855853680945331 : Int) = (602123863650000000000 : Int) * 8269552855853680945331 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082P04AtanReduced - ((q11EdgeS001G028082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082P04AtanReduced * ((q11EdgeS001G028082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (602123863650000000000) (8269552855853680945331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G028082P04AtanRatio = N3.frac (602123863650000000000) (8269552855853680945331) := rfl
  have hInt35 : (8269552855853680945331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8269552855853680945331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (602123863650000000000 : Int) * 8269552855853680945331 = (602123863650000000000 : Int) * 8269552855853680945331 := rfl
  have hBridge38 : ((q11EdgeS001G028082P04AtanReduced - ((q11EdgeS001G028082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082P04AtanReduced * ((q11EdgeS001G028082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G028082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G028082P04AtanDown_exact : rdn q11EdgeS001G028082P04AtanRatio = q11EdgeS001G028082P04AtanDown := by
  have hBridge1 : q11EdgeS001G028082P04AtanRatio = N3.frac (602123863650000000000) (8269552855853680945331) := rfl
  have hInt2 : 0 < (8269552855853680945331 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (80057797680 : Int) * 8269552855853680945331 ≤ (602123863650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6585583937819661367920 rfl
  have hInt4 : (602123863650000000000 : Int) * 1099511627776 < ((80057797680 : Int)+1) * 8269552855853680945331 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1683968918034019577410 rfl
  have hBridge5 : (rdn q11EdgeS001G028082P04AtanRatio) = N3.frac (80057797680) 1099511627776 := root129_rdn_cert (80057797680 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082P04AtanDown = N3.frac (5003612355) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80057797680 : Int) * 68719476736 = (5003612355 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G028082P04AtanRatio) = q11EdgeS001G028082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G028082P04AtanUp_exact : rup q11EdgeS001G028082P04AtanRatio = q11EdgeS001G028082P04AtanUp := by
  have hBridge1 : q11EdgeS001G028082P04AtanRatio = N3.frac (602123863650000000000) (8269552855853680945331) := rfl
  have hInt2 : 0 < (8269552855853680945331 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((80057797681 : Int)-1) * 8269552855853680945331 < (602123863650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6585583937819661367919 rfl
  have hInt4 : (602123863650000000000 : Int) * 1099511627776 ≤ (80057797681 : Int) * 8269552855853680945331 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1683968918034019577411 rfl
  have hBridge5 : (rup q11EdgeS001G028082P04AtanRatio) = N3.frac (80057797681) 1099511627776 := root129_rup_cert (80057797681 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082P04AtanUp = N3.frac (80057797681) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80057797681 : Int) * 1099511627776 = (80057797681 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G028082P04AtanRatio) = q11EdgeS001G028082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G028082P04AtanH0 : Rat := ((25788459227056078459836369485417401252347143012943322187521471096809361030068840633840510694951192886481732311 : Rat) / (11 * 2 ^ 360))
def q11EdgeS001G028082P04AtanH1 : Rat := ((5453219582334516012946380410137203597001184354704330640633358950480306118543433007092451 : Rat) / (33 * 2 ^ 288))
def q11EdgeS001G028082P04AtanH2 : Rat := ((1154066383505982558948776909929029184150386468786902981254999688771 : Rat) / (55 * 2 ^ 216))
def q11EdgeS001G028082P04AtanH3 : Rat := ((244301063113022451848759718965722449955133751 : Rat) / (77 * 2 ^ 144))
def q11EdgeS001G028082P04AtanH4 : Rat := ((51720706082174119536431 : Rat) / (99 * 2 ^ 72))
def q11EdgeS001G028082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082P04AtanP1 : Rat := ((25036136599108646025 : Rat) / (1 * 2 ^ 72))
def q11EdgeS001G028082P04AtanP2 : Rat := ((626808135809227440246688541908748300625 : Rat) / (1 * 2 ^ 144))
def q11EdgeS001G028082P04AtanP3 : Rat := ((15692854109552461811068537312339286377048048489963411265625 : Rat) / (1 * 2 ^ 216))
def q11EdgeS001G028082P04AtanP4 : Rat := ((392888439116638910878550619807591599551504607297302566660644750138825375390625 : Rat) / (1 * 2 ^ 288))
def q11EdgeS001G028082P04AtanP5 : Rat := ((9836408629934752433692457745666262166179757576387782021501243158977832887726842059189699228515625 : Rat) / (1 * 2 ^ 360))
def q11EdgeS001G028082P04AtanP6 : Rat := ((246265670103697589085090168937815901464769149032113007781079645151685871991905232999137545814375879047983164306640625 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS001G028082P04AtanH6_exact : hsum (-q11EdgeS001G028082P04AtanDown ^ 2) 6 0 = q11EdgeS001G028082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G028082P04AtanDown = N3.frac (5003612355) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5003612355 : Int) * (5003612355 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25036136599108646025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P04AtanDown ^ 2) = (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) := pow_two q11EdgeS001G028082P04AtanDown
  have hBridge8 : (q11EdgeS001G028082P04AtanDown ^ 2) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P04AtanDown ^ 2)) = N3.frac (-25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G028082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G028082P04AtanH5_exact : hsum (-q11EdgeS001G028082P04AtanDown ^ 2) 5 1 = q11EdgeS001G028082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G028082P04AtanDown = N3.frac (5003612355) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5003612355 : Int) * (5003612355 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25036136599108646025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P04AtanDown ^ 2) = (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) := pow_two q11EdgeS001G028082P04AtanDown
  have hBridge8 : (q11EdgeS001G028082P04AtanDown ^ 2) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P04AtanDown ^ 2)) = N3.frac (-25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-25036136599108646025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P04AtanDown ^ 2)) * q11EdgeS001G028082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082P04AtanDown ^ 2)) * q11EdgeS001G028082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082P04AtanDown ^ 2)) * q11EdgeS001G028082P04AtanH6)) = q11EdgeS001G028082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P04AtanDown ^ 2) 5 0 q11EdgeS001G028082P04AtanH6 q11EdgeS001G028082P04AtanH5 q11EdgeS001G028082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0d886e2d43b676e9 : q11EdgeS001G028082P04AtanH4 = N3.frac (51720706082174119536431) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G028082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P04AtanH4_exact : hsum (-q11EdgeS001G028082P04AtanDown ^ 2) 4 2 = q11EdgeS001G028082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G028082P04AtanDown = N3.frac (5003612355) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5003612355 : Int) * (5003612355 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25036136599108646025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P04AtanDown ^ 2) = (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) := pow_two q11EdgeS001G028082P04AtanDown
  have hBridge8 : (q11EdgeS001G028082P04AtanDown ^ 2) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P04AtanDown ^ 2)) = N3.frac (-25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P04AtanH4 = N3.frac (51720706082174119536431) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_0d886e2d43b676e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-25036136599108646025 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-25036136599108646025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P04AtanDown ^ 2)) * q11EdgeS001G028082P04AtanH5) = N3.frac (-25036136599108646025) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-25036136599108646025 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51720706082174119536431 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082P04AtanDown ^ 2)) * q11EdgeS001G028082P04AtanH5)) = N3.frac (51720706082174119536431) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51720706082174119536431 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51720706082174119536431 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082P04AtanDown ^ 2)) * q11EdgeS001G028082P04AtanH5)) = q11EdgeS001G028082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P04AtanDown ^ 2) 4 1 q11EdgeS001G028082P04AtanH5 q11EdgeS001G028082P04AtanH4 q11EdgeS001G028082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0250a2c79b8630d2 : q11EdgeS001G028082P04AtanH3 = N3.frac (244301063113022451848759718965722449955133751) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G028082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P04AtanH3_exact : hsum (-q11EdgeS001G028082P04AtanDown ^ 2) 3 3 = q11EdgeS001G028082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G028082P04AtanDown = N3.frac (5003612355) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5003612355 : Int) * (5003612355 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25036136599108646025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P04AtanDown ^ 2) = (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) := pow_two q11EdgeS001G028082P04AtanDown
  have hBridge8 : (q11EdgeS001G028082P04AtanDown ^ 2) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P04AtanDown ^ 2)) = N3.frac (-25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P04AtanH3 = N3.frac (244301063113022451848759718965722449955133751) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_0250a2c79b8630d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P04AtanH4 = N3.frac (51720706082174119536431) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_0d886e2d43b676e9
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-25036136599108646025 : Int) * (51720706082174119536431 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-143876295830628958304740290487075230092975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P04AtanDown ^ 2)) * q11EdgeS001G028082P04AtanH4) = N3.frac (-143876295830628958304740290487075230092975) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-143876295830628958304740290487075230092975 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (244301063113022451848759718965722449955133751 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082P04AtanDown ^ 2)) * q11EdgeS001G028082P04AtanH4)) = N3.frac (244301063113022451848759718965722449955133751) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (244301063113022451848759718965722449955133751 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (244301063113022451848759718965722449955133751 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082P04AtanDown ^ 2)) * q11EdgeS001G028082P04AtanH4)) = q11EdgeS001G028082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P04AtanDown ^ 2) 3 2 q11EdgeS001G028082P04AtanH4 q11EdgeS001G028082P04AtanH3 q11EdgeS001G028082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ce0390bf4777b6cf : q11EdgeS001G028082P04AtanH2 = N3.frac (1154066383505982558948776909929029184150386468786902981254999688771) (((55 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G028082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P04AtanH2_exact : hsum (-q11EdgeS001G028082P04AtanDown ^ 2) 2 4 = q11EdgeS001G028082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G028082P04AtanDown = N3.frac (5003612355) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5003612355 : Int) * (5003612355 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25036136599108646025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P04AtanDown ^ 2) = (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) := pow_two q11EdgeS001G028082P04AtanDown
  have hBridge8 : (q11EdgeS001G028082P04AtanDown ^ 2) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P04AtanDown ^ 2)) = N3.frac (-25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P04AtanH2 = N3.frac (1154066383505982558948776909929029184150386468786902981254999688771) (((55 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_ce0390bf4777b6cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P04AtanH3 = N3.frac (244301063113022451848759718965722449955133751) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_0250a2c79b8630d2
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-25036136599108646025 : Int) * (244301063113022451848759718965722449955133751 : Int) * (((11 * 2 ^ 216 : Nat) : Int) : Int) = (-873764969629298945664278918269114271491916123827448508484212825 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P04AtanDown ^ 2)) * q11EdgeS001G028082P04AtanH3) = N3.frac (-873764969629298945664278918269114271491916123827448508484212825) (((11 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 216 : Nat) : Int) + (-873764969629298945664278918269114271491916123827448508484212825 : Int) * 5) * (((55 * 2 ^ 216 : Nat) : Int) : Int) = (1154066383505982558948776909929029184150386468786902981254999688771 : Int) * 5 * ((11 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082P04AtanDown ^ 2)) * q11EdgeS001G028082P04AtanH3)) = N3.frac (1154066383505982558948776909929029184150386468786902981254999688771) (((55 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (1154066383505982558948776909929029184150386468786902981254999688771 : Int) * ((55 * 2 ^ 216 : Nat) : Int) = (1154066383505982558948776909929029184150386468786902981254999688771 : Int) * ((55 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082P04AtanDown ^ 2)) * q11EdgeS001G028082P04AtanH3)) = q11EdgeS001G028082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P04AtanDown ^ 2) 2 3 q11EdgeS001G028082P04AtanH3 q11EdgeS001G028082P04AtanH2 q11EdgeS001G028082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d109c85e35433872 : q11EdgeS001G028082P04AtanH1 = N3.frac (5453219582334516012946380410137203597001184354704330640633358950480306118543433007092451) (((33 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G028082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P04AtanH1_exact : hsum (-q11EdgeS001G028082P04AtanDown ^ 2) 1 5 = q11EdgeS001G028082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G028082P04AtanDown = N3.frac (5003612355) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5003612355 : Int) * (5003612355 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25036136599108646025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P04AtanDown ^ 2) = (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) := pow_two q11EdgeS001G028082P04AtanDown
  have hBridge8 : (q11EdgeS001G028082P04AtanDown ^ 2) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P04AtanDown ^ 2)) = N3.frac (-25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P04AtanH1 = N3.frac (5453219582334516012946380410137203597001184354704330640633358950480306118543433007092451) (((33 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_d109c85e35433872
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P04AtanH2 = N3.frac (1154066383505982558948776909929029184150386468786902981254999688771) (((55 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_ce0390bf4777b6cf
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-25036136599108646025 : Int) * (1154066383505982558948776909929029184150386468786902981254999688771 : Int) * (((11 * 2 ^ 288 : Nat) : Int) : Int) = (-5778672724379016920941439825941881367944434688831417070581598448149449531478041257055 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((55 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P04AtanDown ^ 2)) * q11EdgeS001G028082P04AtanH2) = N3.frac (-5778672724379016920941439825941881367944434688831417070581598448149449531478041257055) (((11 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 288 : Nat) : Int) + (-5778672724379016920941439825941881367944434688831417070581598448149449531478041257055 : Int) * 3) * (((33 * 2 ^ 288 : Nat) : Int) : Int) = (5453219582334516012946380410137203597001184354704330640633358950480306118543433007092451 : Int) * 3 * ((11 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082P04AtanDown ^ 2)) * q11EdgeS001G028082P04AtanH2)) = N3.frac (5453219582334516012946380410137203597001184354704330640633358950480306118543433007092451) (((33 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (5453219582334516012946380410137203597001184354704330640633358950480306118543433007092451 : Int) * ((33 * 2 ^ 288 : Nat) : Int) = (5453219582334516012946380410137203597001184354704330640633358950480306118543433007092451 : Int) * ((33 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082P04AtanDown ^ 2)) * q11EdgeS001G028082P04AtanH2)) = q11EdgeS001G028082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P04AtanDown ^ 2) 1 4 q11EdgeS001G028082P04AtanH2 q11EdgeS001G028082P04AtanH1 q11EdgeS001G028082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_555d8a3706433b1a : q11EdgeS001G028082P04AtanH0 = N3.frac (25788459227056078459836369485417401252347143012943322187521471096809361030068840633840510694951192886481732311) (((11 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G028082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P04AtanH0_exact : hsum (-q11EdgeS001G028082P04AtanDown ^ 2) 0 6 = q11EdgeS001G028082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G028082P04AtanDown = N3.frac (5003612355) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5003612355 : Int) * (5003612355 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25036136599108646025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P04AtanDown ^ 2) = (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) := pow_two q11EdgeS001G028082P04AtanDown
  have hBridge8 : (q11EdgeS001G028082P04AtanDown ^ 2) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P04AtanDown ^ 2)) = N3.frac (-25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P04AtanH0 = N3.frac (25788459227056078459836369485417401252347143012943322187521471096809361030068840633840510694951192886481732311) (((11 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_555d8a3706433b1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P04AtanH1 = N3.frac (5453219582334516012946380410137203597001184354704330640633358950480306118543433007092451) (((33 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_d109c85e35433872
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-25036136599108646025 : Int) * (5453219582334516012946380410137203597001184354704330640633358950480306118543433007092451 : Int) * (((11 * 2 ^ 360 : Nat) : Int) : Int) = (-45509183456087046947917079265306048785365025048196390258729590044938246191852244260178287281262846869552425 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((33 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P04AtanDown ^ 2)) * q11EdgeS001G028082P04AtanH1) = N3.frac (-45509183456087046947917079265306048785365025048196390258729590044938246191852244260178287281262846869552425) (((11 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 360 : Nat) : Int) + (-45509183456087046947917079265306048785365025048196390258729590044938246191852244260178287281262846869552425 : Int) * 1) * (((11 * 2 ^ 360 : Nat) : Int) : Int) = (25788459227056078459836369485417401252347143012943322187521471096809361030068840633840510694951192886481732311 : Int) * 1 * ((11 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082P04AtanDown ^ 2)) * q11EdgeS001G028082P04AtanH1)) = N3.frac (25788459227056078459836369485417401252347143012943322187521471096809361030068840633840510694951192886481732311) (((11 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (25788459227056078459836369485417401252347143012943322187521471096809361030068840633840510694951192886481732311 : Int) * ((11 * 2 ^ 360 : Nat) : Int) = (25788459227056078459836369485417401252347143012943322187521471096809361030068840633840510694951192886481732311 : Int) * ((11 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082P04AtanDown ^ 2)) * q11EdgeS001G028082P04AtanH1)) = q11EdgeS001G028082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P04AtanDown ^ 2) 0 5 q11EdgeS001G028082P04AtanH1 q11EdgeS001G028082P04AtanH0 q11EdgeS001G028082P04AtanH1_exact hBridge33
theorem q11EdgeS001G028082P04AtanP0_exact : (q11EdgeS001G028082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G028082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G028082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8ae22407c122b379 : q11EdgeS001G028082P04AtanP1 = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G028082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P04AtanP1_exact : (q11EdgeS001G028082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G028082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G028082P04AtanP1 = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_8ae22407c122b379
  have hBridge2 : q11EdgeS001G028082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082P04AtanDown = N3.frac (5003612355) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5003612355 : Int) * (5003612355 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25036136599108646025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P04AtanDown ^ 2) = (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) := pow_two q11EdgeS001G028082P04AtanDown
  have hBridge10 : (q11EdgeS001G028082P04AtanDown ^ 2) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (25036136599108646025 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25036136599108646025 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P04AtanP0 * (q11EdgeS001G028082P04AtanDown ^ 2)) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25036136599108646025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (25036136599108646025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P04AtanP0 * (q11EdgeS001G028082P04AtanDown ^ 2)) = q11EdgeS001G028082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P04AtanDown ^ 2) 0 q11EdgeS001G028082P04AtanP0 q11EdgeS001G028082P04AtanP1 q11EdgeS001G028082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_391e098ebbbb6db5 : q11EdgeS001G028082P04AtanP2 = N3.frac (626808135809227440246688541908748300625) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G028082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P04AtanP2_exact : (q11EdgeS001G028082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G028082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G028082P04AtanP2 = N3.frac (626808135809227440246688541908748300625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_391e098ebbbb6db5
  have hBridge2 : q11EdgeS001G028082P04AtanP1 = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_8ae22407c122b379
  have hBridge3 : q11EdgeS001G028082P04AtanDown = N3.frac (5003612355) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5003612355 : Int) * (5003612355 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25036136599108646025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P04AtanDown ^ 2) = (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) := pow_two q11EdgeS001G028082P04AtanDown
  have hBridge10 : (q11EdgeS001G028082P04AtanDown ^ 2) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25036136599108646025 : Int) * (25036136599108646025 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (626808135809227440246688541908748300625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P04AtanP1 * (q11EdgeS001G028082P04AtanDown ^ 2)) = N3.frac (626808135809227440246688541908748300625) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (626808135809227440246688541908748300625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (626808135809227440246688541908748300625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P04AtanP1 * (q11EdgeS001G028082P04AtanDown ^ 2)) = q11EdgeS001G028082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P04AtanDown ^ 2) 1 q11EdgeS001G028082P04AtanP1 q11EdgeS001G028082P04AtanP2 q11EdgeS001G028082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_965445e0404f0d55 : q11EdgeS001G028082P04AtanP3 = N3.frac (15692854109552461811068537312339286377048048489963411265625) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G028082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P04AtanP3_exact : (q11EdgeS001G028082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G028082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G028082P04AtanP3 = N3.frac (15692854109552461811068537312339286377048048489963411265625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_965445e0404f0d55
  have hBridge2 : q11EdgeS001G028082P04AtanP2 = N3.frac (626808135809227440246688541908748300625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_391e098ebbbb6db5
  have hBridge3 : q11EdgeS001G028082P04AtanDown = N3.frac (5003612355) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5003612355 : Int) * (5003612355 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25036136599108646025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P04AtanDown ^ 2) = (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) := pow_two q11EdgeS001G028082P04AtanDown
  have hBridge10 : (q11EdgeS001G028082P04AtanDown ^ 2) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (626808135809227440246688541908748300625 : Int) * (25036136599108646025 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (15692854109552461811068537312339286377048048489963411265625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P04AtanP2 * (q11EdgeS001G028082P04AtanDown ^ 2)) = N3.frac (15692854109552461811068537312339286377048048489963411265625) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15692854109552461811068537312339286377048048489963411265625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (15692854109552461811068537312339286377048048489963411265625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P04AtanP2 * (q11EdgeS001G028082P04AtanDown ^ 2)) = q11EdgeS001G028082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P04AtanDown ^ 2) 2 q11EdgeS001G028082P04AtanP2 q11EdgeS001G028082P04AtanP3 q11EdgeS001G028082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_92175c6b8bc63f73 : q11EdgeS001G028082P04AtanP4 = N3.frac (392888439116638910878550619807591599551504607297302566660644750138825375390625) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G028082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P04AtanP4_exact : (q11EdgeS001G028082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G028082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G028082P04AtanP4 = N3.frac (392888439116638910878550619807591599551504607297302566660644750138825375390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_92175c6b8bc63f73
  have hBridge2 : q11EdgeS001G028082P04AtanP3 = N3.frac (15692854109552461811068537312339286377048048489963411265625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_965445e0404f0d55
  have hBridge3 : q11EdgeS001G028082P04AtanDown = N3.frac (5003612355) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5003612355 : Int) * (5003612355 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25036136599108646025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P04AtanDown ^ 2) = (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) := pow_two q11EdgeS001G028082P04AtanDown
  have hBridge10 : (q11EdgeS001G028082P04AtanDown ^ 2) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15692854109552461811068537312339286377048048489963411265625 : Int) * (25036136599108646025 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (392888439116638910878550619807591599551504607297302566660644750138825375390625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P04AtanP3 * (q11EdgeS001G028082P04AtanDown ^ 2)) = N3.frac (392888439116638910878550619807591599551504607297302566660644750138825375390625) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (392888439116638910878550619807591599551504607297302566660644750138825375390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (392888439116638910878550619807591599551504607297302566660644750138825375390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P04AtanP3 * (q11EdgeS001G028082P04AtanDown ^ 2)) = q11EdgeS001G028082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P04AtanDown ^ 2) 3 q11EdgeS001G028082P04AtanP3 q11EdgeS001G028082P04AtanP4 q11EdgeS001G028082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_083d694e3b1f457e : q11EdgeS001G028082P04AtanP5 = N3.frac (9836408629934752433692457745666262166179757576387782021501243158977832887726842059189699228515625) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G028082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P04AtanP5_exact : (q11EdgeS001G028082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G028082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G028082P04AtanP5 = N3.frac (9836408629934752433692457745666262166179757576387782021501243158977832887726842059189699228515625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_083d694e3b1f457e
  have hBridge2 : q11EdgeS001G028082P04AtanP4 = N3.frac (392888439116638910878550619807591599551504607297302566660644750138825375390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_92175c6b8bc63f73
  have hBridge3 : q11EdgeS001G028082P04AtanDown = N3.frac (5003612355) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5003612355 : Int) * (5003612355 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25036136599108646025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P04AtanDown ^ 2) = (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) := pow_two q11EdgeS001G028082P04AtanDown
  have hBridge10 : (q11EdgeS001G028082P04AtanDown ^ 2) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (392888439116638910878550619807591599551504607297302566660644750138825375390625 : Int) * (25036136599108646025 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (9836408629934752433692457745666262166179757576387782021501243158977832887726842059189699228515625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P04AtanP4 * (q11EdgeS001G028082P04AtanDown ^ 2)) = N3.frac (9836408629934752433692457745666262166179757576387782021501243158977832887726842059189699228515625) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9836408629934752433692457745666262166179757576387782021501243158977832887726842059189699228515625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (9836408629934752433692457745666262166179757576387782021501243158977832887726842059189699228515625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P04AtanP4 * (q11EdgeS001G028082P04AtanDown ^ 2)) = q11EdgeS001G028082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P04AtanDown ^ 2) 4 q11EdgeS001G028082P04AtanP4 q11EdgeS001G028082P04AtanP5 q11EdgeS001G028082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_131cff5f24d94889 : q11EdgeS001G028082P04AtanP6 = N3.frac (246265670103697589085090168937815901464769149032113007781079645151685871991905232999137545814375879047983164306640625) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS001G028082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P04AtanP6_exact : (q11EdgeS001G028082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G028082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G028082P04AtanP6 = N3.frac (246265670103697589085090168937815901464769149032113007781079645151685871991905232999137545814375879047983164306640625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_131cff5f24d94889
  have hBridge2 : q11EdgeS001G028082P04AtanP5 = N3.frac (9836408629934752433692457745666262166179757576387782021501243158977832887726842059189699228515625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_083d694e3b1f457e
  have hBridge3 : q11EdgeS001G028082P04AtanDown = N3.frac (5003612355) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5003612355 : Int) * (5003612355 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (25036136599108646025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P04AtanDown ^ 2) = (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanDown) := pow_two q11EdgeS001G028082P04AtanDown
  have hBridge10 : (q11EdgeS001G028082P04AtanDown ^ 2) = N3.frac (25036136599108646025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9836408629934752433692457745666262166179757576387782021501243158977832887726842059189699228515625 : Int) * (25036136599108646025 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (246265670103697589085090168937815901464769149032113007781079645151685871991905232999137545814375879047983164306640625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P04AtanP5 * (q11EdgeS001G028082P04AtanDown ^ 2)) = N3.frac (246265670103697589085090168937815901464769149032113007781079645151685871991905232999137545814375879047983164306640625) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (246265670103697589085090168937815901464769149032113007781079645151685871991905232999137545814375879047983164306640625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (246265670103697589085090168937815901464769149032113007781079645151685871991905232999137545814375879047983164306640625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P04AtanP5 * (q11EdgeS001G028082P04AtanDown ^ 2)) = q11EdgeS001G028082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P04AtanDown ^ 2) 5 q11EdgeS001G028082P04AtanP5 q11EdgeS001G028082P04AtanP6 q11EdgeS001G028082P04AtanP5_exact hBridge19
def q11EdgeS001G028082P04AtanSeries : QI := ⟨((7921585091117981100494568698024662931215517516284581343947912120804327125513419134553902689480915796115280337434635821291772928713379132464815 : Rat) / (143 * 2 ^ 468)), ((7921585091217131150854277779993125695445575657125602230185846601539296542187841686116073713705239001176732113524687963516015753851140446888273 : Rat) / (143 * 2 ^ 468))⟩
def q11EdgeS001G028082P04AtanShifted : QI := ⟨((7921585091117981100494568698024662931215517516284581343947912120804327125513419134553902689480915796115280337434635821291772928713379132464815 : Rat) / (143 * 2 ^ 468)), ((7921585091217131150854277779993125695445575657125602230185846601539296542187841686116073713705239001176732113524687963516015753851140446888273 : Rat) / (143 * 2 ^ 468))⟩
def q11EdgeS001G028082P04AtanPositive : QI := ⟨((15571071830958294863741538366291522587117916762944941918327378277157819233833611513675498468964998723090050252326399537333402733478194535334298933759998028159 : Rat) / (13637542724609375 * 2 ^ 468)), ((15571071830967750549443351417145047827272019211416459580347797705867152276996386087624915412522534958781976818711021673788659571539018644558173435425369757313 : Rat) / (13637542724609375 * 2 ^ 468))⟩
def q11EdgeS001G028082P04AtanValue : QI := ⟨((823596029257 : Rat) / 549755813888), ((411798014629 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_68bee4d51456d218 : q11EdgeS001G028082P04AtanSeries.lo = N3.frac (7921585091117981100494568698024662931215517516284581343947912120804327125513419134553902689480915796115280337434635821291772928713379132464815) (((143 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G028082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4ea475716fa88c87 : q11EdgeS001G028082P04AtanSeries.hi = N3.frac (7921585091217131150854277779993125695445575657125602230185846601539296542187841686116073713705239001176732113524687963516015753851140446888273) (((143 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G028082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P04AtanSeries_exact : atser q11EdgeS001G028082P04AtanRatio = q11EdgeS001G028082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G028082P04AtanRatio q11EdgeS001G028082P04AtanDown q11EdgeS001G028082P04AtanUp q11EdgeS001G028082P04AtanH0 q11EdgeS001G028082P04AtanP6 q11EdgeS001G028082P04AtanSeries
    q11EdgeS001G028082P04AtanDown_exact q11EdgeS001G028082P04AtanUp_exact q11EdgeS001G028082P04AtanH0_exact q11EdgeS001G028082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P04AtanDown = N3.frac (5003612355) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G028082P04AtanUp = N3.frac (80057797681) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G028082P04AtanH0 = N3.frac (25788459227056078459836369485417401252347143012943322187521471096809361030068840633840510694951192886481732311) (((11 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_555d8a3706433b1a
  have hBridge7 : q11EdgeS001G028082P04AtanP6 = N3.frac (246265670103697589085090168937815901464769149032113007781079645151685871991905232999137545814375879047983164306640625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_131cff5f24d94889
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (5003612355 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5003612355 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G028082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (5003612355 : Int) * (25788459227056078459836369485417401252347143012943322187521471096809361030068840633840510694951192886481732311 : Int) * (((11 * 2 ^ 396 : Nat) : Int) : Int) = (129035453204911544459486629635579501238236637528515131812228059607770719929707977496010410412767424848788108273122302405 : Int) * 68719476736 * ((11 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanH0) = N3.frac (129035453204911544459486629635579501238236637528515131812228059607770719929707977496010410412767424848788108273122302405) (((11 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5003612355 : Int) * (246265670103697589085090168937815901464769149032113007781079645151685871991905232999137545814375879047983164306640625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1232217949543215387929870315586292871284581511319916937489621247719991278177645483823638328581189685018474198756702039794921875 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanP6) = N3.frac (1232217949543215387929870315586292871284581511319916937489621247719991278177645483823638328581189685018474198756702039794921875) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1232217949543215387929870315586292871284581511319916937489621247719991278177645483823638328581189685018474198756702039794921875 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (1232217949543215387929870315586292871284581511319916937489621247719991278177645483823638328581189685018474198756702039794921875 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanP6) / (13 : Rat)) = N3.frac (1232217949543215387929870315586292871284581511319916937489621247719991278177645483823638328581189685018474198756702039794921875) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : ((129035453204911544459486629635579501238236637528515131812228059607770719929707977496010410412767424848788108273122302405 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (1232217949543215387929870315586292871284581511319916937489621247719991278177645483823638328581189685018474198756702039794921875 : Int) * ((11 * 2 ^ 396 : Nat) : Int)) * (((143 * 2 ^ 468 : Nat) : Int) : Int) = (7921585091117981100494568698024662931215517516284581343947912120804327125513419134553902689480915796115280337434635821291772928713379132464815 : Int) * ((11 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanH0) - ((q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanP6) / (13 : Rat))) = N3.frac (7921585091117981100494568698024662931215517516284581343947912120804327125513419134553902689480915796115280337434635821291772928713379132464815) (((143 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt37 : ((129035453204911544459486629635579501238236637528515131812228059607770719929707977496010410412767424848788108273122302405 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (1232217949543215387929870315586292871284581511319916937489621247719991278177645483823638328581189685018474198756702039794921875 : Int) * ((11 * 2 ^ 396 : Nat) : Int)) * (((143 * 2 ^ 468 : Nat) : Int) : Int) = (7921585091118008209289458648763197388362460414727749604741161158976951897180868974362022597681559916158509123607706227724145576158254620746065 : Int) * ((11 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanH0) + ((q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanP6) / (13 : Rat))) = N3.frac (7921585091118008209289458648763197388362460414727749604741161158976951897180868974362022597681559916158509123607706227724145576158254620746065) (((143 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((80057797681 : Int) * 68719476736 - (5003612355 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS001G028082P04AtanUp - q11EdgeS001G028082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt47 : ((7921585091118008209289458648763197388362460414727749604741161158976951897180868974362022597681559916158509123607706227724145576158254620746065 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 468 : Nat) : Int)) * (((143 * 2 ^ 468 : Nat) : Int) : Int) = (7921585091217131150854277779993125695445575657125602230185846601539296542187841686116073713705239001176732113524687963516015753851140446888273 : Int) * ((143 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanH0) + ((q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G028082P04AtanUp - q11EdgeS001G028082P04AtanDown)) = N3.frac (7921585091217131150854277779993125695445575657125602230185846601539296542187841686116073713705239001176732113524687963516015753851140446888273) (((143 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G028082P04AtanSeries.lo = N3.frac (7921585091117981100494568698024662931215517516284581343947912120804327125513419134553902689480915796115280337434635821291772928713379132464815) (((143 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_68bee4d51456d218
  have hBridge52 : q11EdgeS001G028082P04AtanSeries.hi = N3.frac (7921585091217131150854277779993125695445575657125602230185846601539296542187841686116073713705239001176732113524687963516015753851140446888273) (((143 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4ea475716fa88c87
  have hInt53 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt54 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (7921585091117981100494568698024662931215517516284581343947912120804327125513419134553902689480915796115280337434635821291772928713379132464815 : Int) * ((143 * 2 ^ 468 : Nat) : Int) = (7921585091117981100494568698024662931215517516284581343947912120804327125513419134553902689480915796115280337434635821291772928713379132464815 : Int) * ((143 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanH0) - ((q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanP6) / (13 : Rat))) = q11EdgeS001G028082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt58 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (7921585091217131150854277779993125695445575657125602230185846601539296542187841686116073713705239001176732113524687963516015753851140446888273 : Int) * ((143 * 2 ^ 468 : Nat) : Int) = (7921585091217131150854277779993125695445575657125602230185846601539296542187841686116073713705239001176732113524687963516015753851140446888273 : Int) * ((143 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanH0) + ((q11EdgeS001G028082P04AtanDown * q11EdgeS001G028082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G028082P04AtanUp - q11EdgeS001G028082P04AtanDown)) = q11EdgeS001G028082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_291b08ce3d2ba92d : q11EdgeS001G028082P04AtanShifted.lo = N3.frac (7921585091117981100494568698024662931215517516284581343947912120804327125513419134553902689480915796115280337434635821291772928713379132464815) (((143 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G028082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69402b1351915031 : q11EdgeS001G028082P04AtanShifted.hi = N3.frac (7921585091217131150854277779993125695445575657125602230185846601539296542187841686116073713705239001176732113524687963516015753851140446888273) (((143 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G028082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P04AtanShifted_exact : atanS q11EdgeS001G028082P04AtanReduced = q11EdgeS001G028082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G028082P04AtanReduced q11EdgeS001G028082P04AtanRatio q11EdgeS001G028082P04AtanIndex q11EdgeS001G028082P04AtanSeries q11EdgeS001G028082P04AtanShifted
    q11EdgeS001G028082P04AtanIndex_exact q11EdgeS001G028082P04AtanRatio_exact q11EdgeS001G028082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P04AtanSeries.lo = N3.frac (7921585091117981100494568698024662931215517516284581343947912120804327125513419134553902689480915796115280337434635821291772928713379132464815) (((143 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_68bee4d51456d218
  have hBridge5 : q11EdgeS001G028082P04AtanSeries.hi = N3.frac (7921585091217131150854277779993125695445575657125602230185846601539296542187841686116073713705239001176732113524687963516015753851140446888273) (((143 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4ea475716fa88c87
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt8 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt9 : ((0 : Int) * ((143 * 2 ^ 468 : Nat) : Int) + (7921585091117981100494568698024662931215517516284581343947912120804327125513419134553902689480915796115280337434635821291772928713379132464815 : Int) * 1) * (((143 * 2 ^ 468 : Nat) : Int) : Int) = (7921585091117981100494568698024662931215517516284581343947912120804327125513419134553902689480915796115280337434635821291772928713379132464815 : Int) * 1 * ((143 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G028082P04AtanSeries.lo) = N3.frac (7921585091117981100494568698024662931215517516284581343947912120804327125513419134553902689480915796115280337434635821291772928713379132464815) (((143 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt13 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt14 : ((0 : Int) * ((143 * 2 ^ 468 : Nat) : Int) + (7921585091217131150854277779993125695445575657125602230185846601539296542187841686116073713705239001176732113524687963516015753851140446888273 : Int) * 1) * (((143 * 2 ^ 468 : Nat) : Int) : Int) = (7921585091217131150854277779993125695445575657125602230185846601539296542187841686116073713705239001176732113524687963516015753851140446888273 : Int) * 1 * ((143 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G028082P04AtanSeries.hi) = N3.frac (7921585091217131150854277779993125695445575657125602230185846601539296542187841686116073713705239001176732113524687963516015753851140446888273) (((143 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G028082P04AtanShifted.lo = N3.frac (7921585091117981100494568698024662931215517516284581343947912120804327125513419134553902689480915796115280337434635821291772928713379132464815) (((143 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_291b08ce3d2ba92d
  have hBridge17 : q11EdgeS001G028082P04AtanShifted.hi = N3.frac (7921585091217131150854277779993125695445575657125602230185846601539296542187841686116073713705239001176732113524687963516015753851140446888273) (((143 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_69402b1351915031
  have hInt18 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt19 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt20 : (7921585091117981100494568698024662931215517516284581343947912120804327125513419134553902689480915796115280337434635821291772928713379132464815 : Int) * ((143 * 2 ^ 468 : Nat) : Int) = (7921585091117981100494568698024662931215517516284581343947912120804327125513419134553902689480915796115280337434635821291772928713379132464815 : Int) * ((143 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G028082P04AtanSeries.lo) = q11EdgeS001G028082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt23 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt24 : (7921585091217131150854277779993125695445575657125602230185846601539296542187841686116073713705239001176732113524687963516015753851140446888273 : Int) * ((143 * 2 ^ 468 : Nat) : Int) = (7921585091217131150854277779993125695445575657125602230185846601539296542187841686116073713705239001176732113524687963516015753851140446888273 : Int) * ((143 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G028082P04AtanSeries.hi) = q11EdgeS001G028082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G028082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_40b8fb01dc6fb9d0 : q11EdgeS001G028082P04AtanPositive.lo = N3.frac (15571071830958294863741538366291522587117916762944941918327378277157819233833611513675498468964998723090050252326399537333402733478194535334298933759998028159) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G028082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44bce491fbb998fa : q11EdgeS001G028082P04AtanPositive.hi = N3.frac (15571071830967750549443351417145047827272019211416459580347797705867152276996386087624915412522534958781976818711021673788659571539018644558173435425369757313) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G028082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P04AtanPositive_exact : atanP q11EdgeS001G028082P04AtanMagnitude = q11EdgeS001G028082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G028082P04AtanMagnitude q11EdgeS001G028082P04AtanReduced q11EdgeS001G028082P04AtanShifted q11EdgeS001G028082P04AtanPositive
    q11EdgeS001G028082P04AtanReduced_exact q11EdgeS001G028082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P04AtanMagnitude = N3.frac (8269552855853680945331) (602123863650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt7 : (1 : Int) * 602123863650000000000 < (8269552855853680945331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7667428992203680945330 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G028082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G028082P04AtanShifted.lo = N3.frac (7921585091117981100494568698024662931215517516284581343947912120804327125513419134553902689480915796115280337434635821291772928713379132464815) (((143 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_291b08ce3d2ba92d
  have hBridge24 : q11EdgeS001G028082P04AtanShifted.hi = N3.frac (7921585091217131150854277779993125695445575657125602230185846601539296542187841686116073713705239001176732113524687963516015753851140446888273) (((143 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_69402b1351915031
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((143 * 2 ^ 468 : Nat) : Int) - (7921585091217131150854277779993125695445575657125602230185846601539296542187841686116073713705239001176732113524687963516015753851140446888273 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) = (15571071830958294863741538366291522587117916762944941918327378277157819233833611513675498468964998723090050252326399537333402733478194535334298933759998028159 : Int) * 100000000000000000000 * ((143 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082P04AtanShifted.hi) = N3.frac (15571071830958294863741538366291522587117916762944941918327378277157819233833611513675498468964998723090050252326399537333402733478194535334298933759998028159) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((143 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt42 : (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((143 * 2 ^ 468 : Nat) : Int) - (7921585091117981100494568698024662931215517516284581343947912120804327125513419134553902689480915796115280337434635821291772928713379132464815 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) = (15571071830967750549443351417145047827272019211416459580347797705867152276996386087624915412522534958781976818711021673788659571539018644558173435425369757313 : Int) * 200000000000000000000 * ((143 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082P04AtanShifted.lo) = N3.frac (15571071830967750549443351417145047827272019211416459580347797705867152276996386087624915412522534958781976818711021673788659571539018644558173435425369757313) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G028082P04AtanPositive.lo = N3.frac (15571071830958294863741538366291522587117916762944941918327378277157819233833611513675498468964998723090050252326399537333402733478194535334298933759998028159) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_40b8fb01dc6fb9d0
  have hBridge46 : q11EdgeS001G028082P04AtanPositive.hi = N3.frac (15571071830967750549443351417145047827272019211416459580347797705867152276996386087624915412522534958781976818711021673788659571539018644558173435425369757313) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_44bce491fbb998fa
  have hInt47 : (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (15571071830958294863741538366291522587117916762944941918327378277157819233833611513675498468964998723090050252326399537333402733478194535334298933759998028159 : Int) * ((13637542724609375 * 2 ^ 468 : Nat) : Int) = (15571071830958294863741538366291522587117916762944941918327378277157819233833611513675498468964998723090050252326399537333402733478194535334298933759998028159 : Int) * ((13637542724609375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082P04AtanShifted.hi) = q11EdgeS001G028082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (15571071830967750549443351417145047827272019211416459580347797705867152276996386087624915412522534958781976818711021673788659571539018644558173435425369757313 : Int) * ((13637542724609375 * 2 ^ 468 : Nat) : Int) = (15571071830967750549443351417145047827272019211416459580347797705867152276996386087624915412522534958781976818711021673788659571539018644558173435425369757313 : Int) * ((13637542724609375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082P04AtanShifted.lo) = q11EdgeS001G028082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G028082P04AtanValue_exact : atanI q11EdgeS001G028082P04AtanArgument = q11EdgeS001G028082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G028082P04AtanArgument q11EdgeS001G028082P04AtanMagnitude q11EdgeS001G028082P04AtanPositive q11EdgeS001G028082P04AtanValue
    q11EdgeS001G028082P04AtanMagnitude_exact q11EdgeS001G028082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P04AtanArgument = N3.frac (8269552855853680945331) (602123863650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt7 : (0 : Int) * 602123863650000000000 ≤ (8269552855853680945331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8269552855853680945331 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G028082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082P04AtanPositive.lo = N3.frac (15571071830958294863741538366291522587117916762944941918327378277157819233833611513675498468964998723090050252326399537333402733478194535334298933759998028159) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_40b8fb01dc6fb9d0
  have hBridge10 : q11EdgeS001G028082P04AtanPositive.hi = N3.frac (15571071830967750549443351417145047827272019211416459580347797705867152276996386087624915412522534958781976818711021673788659571539018644558173435425369757313) (((13637542724609375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_44bce491fbb998fa
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1647192058514 : Int) * ((13637542724609375 * 2 ^ 468 : Nat) : Int) ≤ (15571071830958294863741538366291522587117916762944941918327378277157819233833611513675498468964998723090050252326399537333402733478194535334298933759998028159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7538508322492703136732714462201658399703736678393153022110901393991536089758947820404059353457779181623165876702679163386180106250238051036632055652374544384 rfl
  have hInt13 : (15571071830958294863741538366291522587117916762944941918327378277157819233833611513675498468964998723090050252326399537333402733478194535334298933759998028159 : Int) * 1099511627776 < ((1647192058514 : Int)+1) * ((13637542724609375 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2855285434934475398122615990596806441553334779435495239914408454291605730262642483160472671749039805895738182266927181063364697038951529763367944347625455615 rfl
  have hBridge14 : (rdn q11EdgeS001G028082P04AtanPositive.lo) = N3.frac (1647192058514) 1099511627776 := root129_rdn_cert (1647192058514 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1647192058516 : Int)-1) * ((13637542724609375 * 2 ^ 468 : Nat) : Int) < (15571071830967750549443351417145047827272019211416459580347797705867152276996386087624915412522534958781976818711021673788659571539018644558173435425369757313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7541350942804241100277586959141693761632212961769683770540352596914333401405666213900910145984728861118670366335309427348182931728517797870324829898709925887 rfl
  have hInt17 : (15571071830967750549443351417145047827272019211416459580347797705867152276996386087624915412522534958781976818711021673788659571539018644558173435425369757313 : Int) * 1099511627776 ≤ (1647192058516 : Int) * ((13637542724609375 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2852442814622937434577743493656771079624858496058964491484957251368808418615924089663621879222090126400233692634296917101361871560671782929675170101290074112 rfl
  have hBridge18 : (rup q11EdgeS001G028082P04AtanPositive.hi) = N3.frac (1647192058516) 1099511627776 := root129_rup_cert (1647192058516 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G028082P04AtanValue.lo = N3.frac (823596029257) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G028082P04AtanValue.hi = N3.frac (411798014629) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1647192058514 : Int) * 549755813888 = (823596029257 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G028082P04AtanPositive.lo) = q11EdgeS001G028082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1647192058516 : Int) * 274877906944 = (411798014629 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G028082P04AtanPositive.hi) = q11EdgeS001G028082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G028082P04 : EV := ⟨⟨((-703438472631 : Rat) / 1099511627776), ((-351719235631 : Rat) / 549755813888)⟩, ⟨((1106163074679 : Rat) / 2199023255552), ((1106163076337 : Rat) / 2199023255552)⟩, ⟨((823596029257 : Rat) / 549755813888), ((411798014629 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G028082P04AtU_exact : edge q11EdgeS001G028082P04U q11EdgeS001G028082Y = q11EdgeS001G028082P04 := by
  refine q11Edge082_exact q11EdgeS001G028082P04U q11EdgeS001G028082Y q11EdgeS001G028082P04LogArgument q11EdgeS001G028082P04AtanArgument q11EdgeS001G028082P04LogValue q11EdgeS001G028082P04AtanValue q11EdgeS001G028082P04
    q11EdgeS001G028082P04LogArgument_exact q11EdgeS001G028082P04AtanArgument_exact q11EdgeS001G028082P04LogValue_exact q11EdgeS001G028082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P04U = N3.frac (8269552855853680945331) (5013827087476470845000) := rfl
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
  have hInt18 : (0 : Int) * 5013827087476470845000 ≤ (8269552855853680945331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8269552855853680945331 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G028082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002765417495294169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002765417495294168 rfl
  have hInt22 : (0 : Int) * 1002765417495294169 ≤ (120424772730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120424772730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G028082P04LogValue.lo = N3.frac (1106163074679) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G028082P04LogValue.hi = N3.frac (1106163076337) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1106163074679 : Int) * (2199023255552 : Int) = (1106163074679 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P04LogValue.lo) = N3.frac (1106163074679) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1106163076337 : Int) * (2199023255552 : Int) = (1106163076337 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P04LogValue.hi) = N3.frac (1106163076337) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G028082P04AtanValue.lo = N3.frac (823596029257) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G028082P04AtanValue.hi = N3.frac (411798014629) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1106163074679 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1092860180873 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1092860180873) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8269552855853680945331 : Int) * (-1092860180873 : Int) * (11025522364677311205771512381440000 : Int) = (-9037465029787087454737270284853963 : Int) * 5013827087476470845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9037465029787087454737270284853963) (11025522364677311205771512381440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4306844673702074689754497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (120424772730000000 : Int) * (823596029257 : Int) * (4306844673702074689754497024 : Int) = (774854411285973873137578125 : Int) * 1002765417495294169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G028082Y * q11EdgeS001G028082P04AtanValue.lo) = N3.frac (774854411285973873137578125) (4306844673702074689754497024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4306844673702074689754497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9037465029787087454737270284853963 : Int) * 4306844673702074689754497024 + (774854411285973873137578125 : Int) * 11025522364677311205771512381440000) * (11025522364677311205771512381440000 : Int) = (-7053837736894994339505070284853963 : Int) * 11025522364677311205771512381440000 * 4306844673702074689754497024 := rfl
  have hBridge57 : ((q11EdgeS001G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P04AtanValue.lo)) = N3.frac (-7053837736894994339505070284853963) (11025522364677311205771512381440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1106163076337 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1092860179215 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1092860179215) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2205104472935462241154302476288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8269552855853680945331 : Int) * (-1092860179215 : Int) * (2205104472935462241154302476288000 : Int) = (-1807493003215233763946373455499033 : Int) * 5013827087476470845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P04LogValue.hi) - (1 : Rat))) = N3.frac (-1807493003215233763946373455499033) (2205104472935462241154302476288000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2153422336851037344877248512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (120424772730000000 : Int) * (411798014629 : Int) * (2153422336851037344877248512 : Int) = (387427205643457345837265625 : Int) * 1002765417495294169 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G028082Y * q11EdgeS001G028082P04AtanValue.hi) = N3.frac (387427205643457345837265625) (2153422336851037344877248512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2205104472935462241154302476288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2153422336851037344877248512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2205104472935462241154302476288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1807493003215233763946373455499033 : Int) * 2153422336851037344877248512 + (387427205643457345837265625 : Int) * 2205104472935462241154302476288000) * (2205104472935462241154302476288000 : Int) = (-1410767544636333441809013455499033 : Int) * 2205104472935462241154302476288000 * 2153422336851037344877248512 := rfl
  have hBridge77 : ((q11EdgeS001G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P04AtanValue.hi)) = N3.frac (-1410767544636333441809013455499033) (2205104472935462241154302476288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11025522364677311205771512381440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-703438472631 : Int) * 11025522364677311205771512381440000 ≤ (-7053837736894994339505070284853963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6347941552247810465990215794163712 rfl
  have hInt80 : (-7053837736894994339505070284853963 : Int) * 1099511627776 < ((-703438472631 : Int)+1) * 11025522364677311205771512381440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4677580812429500739781296587276287 rfl
  have hBridge81 : (rdn ((q11EdgeS001G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P04AtanValue.lo))) = N3.frac (-703438472631) 1099511627776 := root129_rdn_cert (-703438472631 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2205104472935462241154302476288000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-703438471262 : Int)-1) * 2205104472935462241154302476288000 < (-1410767544636333441809013455499033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279196422109419850697714687803391 rfl
  have hInt84 : (-1410767544636333441809013455499033 : Int) * 1099511627776 ≤ (-703438471262 : Int) * 2205104472935462241154302476288000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1925908050826042390456587788484608 rfl
  have hBridge85 : (rup ((q11EdgeS001G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P04AtanValue.hi))) = N3.frac (-703438471262) 1099511627776 := root129_rup_cert (-703438471262 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G028082P04.g.lo = N3.frac (-703438472631) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-703438472631 : Int) * 1099511627776 = (-703438472631 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P04AtanValue.lo))) = q11EdgeS001G028082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G028082P04.g.hi = N3.frac (-351719235631) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-703438471262 : Int) * 549755813888 = (-351719235631 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P04AtanValue.hi))) = q11EdgeS001G028082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G028082P04.l.lo = N3.frac (1106163074679) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1106163074679 : Int) * 2199023255552 = (1106163074679 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P04LogValue.lo) = q11EdgeS001G028082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G028082P04.l.hi = N3.frac (1106163076337) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1106163076337 : Int) * 2199023255552 = (1106163076337 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P04LogValue.hi) = q11EdgeS001G028082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G028082P04.a.lo = N3.frac (823596029257) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (823596029257 : Int) * 549755813888 = (823596029257 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G028082P04AtanValue.lo = q11EdgeS001G028082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G028082P04.a.hi = N3.frac (411798014629) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (411798014629 : Int) * 274877906944 = (411798014629 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G028082P04AtanValue.hi = q11EdgeS001G028082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G028082P04_exact : edge (q11EdgeS001G028082X - pinnedEdge 4) q11EdgeS001G028082Y = q11EdgeS001G028082P04 := by
  rw [q11EdgeS001G028082P04U_exact]
  exact q11EdgeS001G028082P04AtU_exact

end Li2Lean.P0.Q11Data
end
