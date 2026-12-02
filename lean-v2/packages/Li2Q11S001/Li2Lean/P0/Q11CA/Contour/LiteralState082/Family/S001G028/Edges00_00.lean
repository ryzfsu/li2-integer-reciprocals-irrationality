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
def q11EdgeS001G028082P00U : Rat := ((10776466399591916367831 : Rat) / 5013827087476470845000)
def q11EdgeS001G028082P00LogArgument : Rat := ((116494781208710364690570657007644243691644561 : Rat) / 25138462063112790426880581496135014025000000)
def q11EdgeS001G028082P00AtanArgument : Rat := ((3592155466530638789277 : Rat) / 200707954550000000000)
theorem q11EdgeS001G028082P00U_exact : q11EdgeS001G028082X - pinnedEdge 0 = q11EdgeS001G028082P00U := by
  have hBridge1 : q11EdgeS001G028082X = N3.frac (12029923171461034079081) (5013827087476470845000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029923171461034079081 : Int) * 32 - (8 : Int) * 5013827087476470845000) * (5013827087476470845000 : Int) = (10776466399591916367831 : Int) * 5013827087476470845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G028082X - pinnedEdge 0) = N3.frac (10776466399591916367831) (5013827087476470845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G028082P00U = N3.frac (10776466399591916367831) (5013827087476470845000) := rfl
  have hInt9 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10776466399591916367831 : Int) * 5013827087476470845000 = (10776466399591916367831 : Int) * 5013827087476470845000 := rfl
  have hBridge12 : (q11EdgeS001G028082X - pinnedEdge 0) = q11EdgeS001G028082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G028082P00LogArgument_exact : q11EdgeS001G028082P00U ^ 2 + q11EdgeS001G028082Y ^ 2 = q11EdgeS001G028082P00LogArgument := by
  have hBridge1 : q11EdgeS001G028082P00U = N3.frac (10776466399591916367831) (5013827087476470845000) := rfl
  have hInt2 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10776466399591916367831 : Int) * (10776466399591916367831 : Int) * (25138462063112790426880581496135014025000000 : Int) = (116132228061533560899248157007644243691644561 : Int) * 5013827087476470845000 * 5013827087476470845000 := rfl
  have hBridge6 : (q11EdgeS001G028082P00U * q11EdgeS001G028082P00U) = N3.frac (116132228061533560899248157007644243691644561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P00U ^ 2) = (q11EdgeS001G028082P00U * q11EdgeS001G028082P00U) := pow_two q11EdgeS001G028082P00U
  have hBridge8 : (q11EdgeS001G028082P00U ^ 2) = N3.frac (116132228061533560899248157007644243691644561) (25138462063112790426880581496135014025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((116132228061533560899248157007644243691644561 : Int) * 1005538482524511617075223259845400561 + (14502125887072151652900000000000000 : Int) * 25138462063112790426880581496135014025000000) * (25138462063112790426880581496135014025000000 : Int) = (116494781208710364690570657007644243691644561 : Int) * 25138462063112790426880581496135014025000000 * 1005538482524511617075223259845400561 := rfl
  have hBridge21 : ((q11EdgeS001G028082P00U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = N3.frac (116494781208710364690570657007644243691644561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G028082P00LogArgument = N3.frac (116494781208710364690570657007644243691644561) (25138462063112790426880581496135014025000000) := rfl
  have hInt23 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116494781208710364690570657007644243691644561 : Int) * 25138462063112790426880581496135014025000000 = (116494781208710364690570657007644243691644561 : Int) * 25138462063112790426880581496135014025000000 := rfl
  have hBridge26 : ((q11EdgeS001G028082P00U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = q11EdgeS001G028082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G028082P00AtanArgument_exact : q11EdgeS001G028082P00U / q11EdgeS001G028082Y = q11EdgeS001G028082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G028082P00U = N3.frac (10776466399591916367831) (5013827087476470845000) := rfl
  have hBridge2 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200707954550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (120424772730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10776466399591916367831 : Int) * 1002765417495294169 * (200707954550000000000 : Int) = (3592155466530638789277 : Int) * 5013827087476470845000 * (120424772730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G028082P00U / q11EdgeS001G028082Y) = N3.frac (3592155466530638789277) (200707954550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G028082P00AtanArgument = N3.frac (3592155466530638789277) (200707954550000000000) := rfl
  have hInt10 : (200707954550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (200707954550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592155466530638789277 : Int) * 200707954550000000000 = (3592155466530638789277 : Int) * 200707954550000000000 := rfl
  have hBridge13 : (q11EdgeS001G028082P00U / q11EdgeS001G028082Y) = q11EdgeS001G028082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G028082P00LogK : Int := 2
def q11EdgeS001G028082P00LogDown : Rat := ((1273818642849 : Rat) / 1099511627776)
def q11EdgeS001G028082P00LogUp : Rat := ((636909321425 : Rat) / 549755813888)
def q11EdgeS001G028082P00LogY : Rat := ((174307015073 : Rat) / 2373330270625)
theorem q11EdgeS001G028082P00LogK_exact : logRed q11EdgeS001G028082P00LogArgument = q11EdgeS001G028082P00LogK := by
  have hBridge1 : q11EdgeS001G028082P00LogArgument = N3.frac (116494781208710364690570657007644243691644561) (25138462063112790426880581496135014025000000) := rfl
  have hInt2 : (25138462063112790426880581496135014025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2141398659484717852985838446835136984493041 : Int) * 116494781208710364690570657007644243691644561 + (-9923509548475857268723317850086931557548486 : Int) * 25138462063112790426880581496135014025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G028082P00LogArgument.num = (116494781208710364690570657007644243691644561 : Int) ∧ q11EdgeS001G028082P00LogArgument.den = (25138462063112790426880581496135014025000000 : Nat) := N3.canonical hInt2 (2141398659484717852985838446835136984493041) (-9923509548475857268723317850086931557548486) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116494781208710364690570657007644243691644561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116494781208710364690570657007644243691644561 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116494781208710364690570657007644243691644561 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25138462063112790426880581496135014025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25138462063112790426880581496135014025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25138462063112790426880581496135014025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100553848252451161707522325984540056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116494781208710364690570657007644243691644561 : Int) * 1 * (100553848252451161707522325984540056100000000 : Int) = (116494781208710364690570657007644243691644561 : Int) * 25138462063112790426880581496135014025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G028082P00LogArgument / pow2z (2 : Int)) = N3.frac (116494781208710364690570657007644243691644561) (100553848252451161707522325984540056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100553848252451161707522325984540056100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100553848252451161707522325984540056099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116494781208710364690570657007644243691644561 : Int) * 3 ≤ (4 : Int) * 100553848252451161707522325984540056100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52731049383673552758377332915227493325066317 rfl
  have hBridge42 : (q11EdgeS001G028082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100553848252451161707522325984540056100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100553848252451161707522325984540056099999999 rfl
  have hInt45 : (2 : Int) * 100553848252451161707522325984540056100000000 ≤ (116494781208710364690570657007644243691644561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148376647121228770656667319053852618874933683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G028082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G028082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G028082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116494781208710364690570657007644243691644561 : Int) - (Nat.log2 25138462063112790426880581496135014025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G028082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G028082P00LogDown_exact : rdn (q11EdgeS001G028082P00LogArgument / pow2z q11EdgeS001G028082P00LogK) = q11EdgeS001G028082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G028082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G028082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P00LogArgument = N3.frac (116494781208710364690570657007644243691644561) (25138462063112790426880581496135014025000000) := rfl
  have hInt10 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100553848252451161707522325984540056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116494781208710364690570657007644243691644561 : Int) * 1 * (100553848252451161707522325984540056100000000 : Int) = (116494781208710364690570657007644243691644561 : Int) * 25138462063112790426880581496135014025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P00LogArgument / pow2z q11EdgeS001G028082P00LogK) = N3.frac (116494781208710364690570657007644243691644561) (100553848252451161707522325984540056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100553848252451161707522325984540056100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1273818642849 : Int) * 100553848252451161707522325984540056100000000 ≤ (116494781208710364690570657007644243691644561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16480726722410884822121639736206846626926336 rfl
  have hInt18 : (116494781208710364690570657007644243691644561 : Int) * 1099511627776 < ((1273818642849 : Int)+1) * 100553848252451161707522325984540056100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84073121530040276885400686248333209473073663 rfl
  have hBridge19 : (rdn (q11EdgeS001G028082P00LogArgument / pow2z q11EdgeS001G028082P00LogK)) = N3.frac (1273818642849) 1099511627776 := root129_rdn_cert (1273818642849 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082P00LogDown = N3.frac (1273818642849) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1273818642849 : Int) * 1099511627776 = (1273818642849 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G028082P00LogArgument / pow2z q11EdgeS001G028082P00LogK)) = q11EdgeS001G028082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082P00LogUp_exact : rup (q11EdgeS001G028082P00LogArgument / pow2z q11EdgeS001G028082P00LogK) = q11EdgeS001G028082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G028082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G028082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P00LogArgument = N3.frac (116494781208710364690570657007644243691644561) (25138462063112790426880581496135014025000000) := rfl
  have hInt10 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100553848252451161707522325984540056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116494781208710364690570657007644243691644561 : Int) * 1 * (100553848252451161707522325984540056100000000 : Int) = (116494781208710364690570657007644243691644561 : Int) * 25138462063112790426880581496135014025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P00LogArgument / pow2z q11EdgeS001G028082P00LogK) = N3.frac (116494781208710364690570657007644243691644561) (100553848252451161707522325984540056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100553848252451161707522325984540056100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1273818642850 : Int)-1) * 100553848252451161707522325984540056100000000 < (116494781208710364690570657007644243691644561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16480726722410884822121639736206846626926335 rfl
  have hInt18 : (116494781208710364690570657007644243691644561 : Int) * 1099511627776 ≤ (1273818642850 : Int) * 100553848252451161707522325984540056100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84073121530040276885400686248333209473073664 rfl
  have hBridge19 : (rup (q11EdgeS001G028082P00LogArgument / pow2z q11EdgeS001G028082P00LogK)) = N3.frac (1273818642850) 1099511627776 := root129_rup_cert (1273818642850 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082P00LogUp = N3.frac (636909321425) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1273818642850 : Int) * 549755813888 = (636909321425 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G028082P00LogArgument / pow2z q11EdgeS001G028082P00LogK)) = q11EdgeS001G028082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082P00LogY_exact : logCoordinate q11EdgeS001G028082P00LogDown = q11EdgeS001G028082P00LogY := by
  have hBridge1 : q11EdgeS001G028082P00LogDown = N3.frac (1273818642849) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1273818642849 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (174307015073 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G028082P00LogDown - (1 : Rat)) = N3.frac (174307015073) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1273818642849 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2373330270625 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G028082P00LogDown + (1 : Rat)) = N3.frac (2373330270625) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (174307015073 : Int) * 1099511627776 * (2373330270625 : Int) = (174307015073 : Int) * 1099511627776 * (2373330270625 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G028082P00LogDown - (1 : Rat)) / (q11EdgeS001G028082P00LogDown + (1 : Rat))) = N3.frac (174307015073) (2373330270625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G028082P00LogDown = ((q11EdgeS001G028082P00LogDown - (1 : Rat)) / (q11EdgeS001G028082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G028082P00LogDown = N3.frac (174307015073) (2373330270625) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G028082P00LogY = N3.frac (174307015073) (2373330270625) := rfl
  have hInt23 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (174307015073 : Int) * 2373330270625 = (174307015073 : Int) * 2373330270625 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G028082P00LogDown = q11EdgeS001G028082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G028082P00LogH0 : Rat := ((3936386343763800408908234653218221419899120224737975235182152047906067475339746461569208689967035424487359893795353048718310012 : Rat) / 3929298472040940145277859176121146785696965992115571320986790497993376315537729372748843526066586100569111295044422149658203125)
def q11EdgeS001G028082P00LogH1 : Rat := ((233284625246519175544593898424989889563705594100045950674724003773528930783873619671467537927031772103 : Rat) / 697587455811390251993065540277259968900783704140182824973647689942708563638390344567596912384033203125)
def q11EdgeS001G028082P00LogH2 : Rat := ((24865053256559396434724307949802766961079534523970313513002619795269841956832 : Rat) / 123846091603381274130737297672473993883880334031424539623982727527618408203125)
def q11EdgeS001G028082P00LogH3 : Rat := ((3154235569884289339092504628333978526204851580099183 : Rat) / 21986998587285474345496507576825735916267852783203125)
def q11EdgeS001G028082P00LogH4 : Rat := ((62233108727647224559554836 : Rat) / 557636960773028638051171875)
def q11EdgeS001G028082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082P00LogP1 : Rat := ((30382935503659049195329 : Rat) / 5632696573464935737890625)
def q11EdgeS001G028082P00LogP2 : Rat := ((923122769819505561399404457572837802395418241 : Rat) / 31727270688723628204179664613024149951324462890625)
def q11EdgeS001G028082P00LogP3 : Rat := ((28047179577385135741987334883855148785803445793088443323407458596289 : Rat) / 178710088893768072338726259267639240813680135687481298158705234527587890625)
def q11EdgeS001G028082P00LogP4 : Rat := ((852155648159235847771424880815715171968048843047240188998450193522212510246648149315534081 : Rat) / 1006619705355541489167482742102828237952068837143120959557933174520502977833175100386142730712890625)
def q11EdgeS001G028082P00LogP5 : Rat := ((25890990097100835930819135265766624804345148388281268091797895459636869575152535825753976209147167521202925507649 : Rat) / 5669983365138441768077718868861683673444395371018140434324373012977455000775944260820842028956112699233926832675933837890625)
def q11EdgeS001G028082P00LogP6 : Rat := ((786644282246089841563228170233999727089157738269722091564229212050506674410251848872824706336711832007205521238001451764383802284571521 : Rat) / 31937295872418486517309638335343864033687528529744617457256749631086929097304101898617720140317196539363567426258899928370738052763044834136962890625)
theorem q11EdgeS001G028082P00LogH6_exact : hsum (q11EdgeS001G028082P00LogY ^ 2) 6 0 = q11EdgeS001G028082P00LogH6 := by
  have hBridge1 : q11EdgeS001G028082P00LogY = N3.frac (174307015073) (2373330270625) := rfl
  have hInt2 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174307015073 : Int) * (174307015073 : Int) * (5632696573464935737890625 : Int) = (30382935503659049195329 : Int) * 2373330270625 * 2373330270625 := rfl
  have hBridge6 : (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) = N3.frac (30382935503659049195329) (5632696573464935737890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P00LogY ^ 2) = (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) := pow_two q11EdgeS001G028082P00LogY
  have hBridge8 : (q11EdgeS001G028082P00LogY ^ 2) = N3.frac (30382935503659049195329) (5632696573464935737890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G028082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G028082P00LogH5_exact : hsum (q11EdgeS001G028082P00LogY ^ 2) 5 1 = q11EdgeS001G028082P00LogH5 := by
  have hBridge1 : q11EdgeS001G028082P00LogY = N3.frac (174307015073) (2373330270625) := rfl
  have hInt2 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174307015073 : Int) * (174307015073 : Int) * (5632696573464935737890625 : Int) = (30382935503659049195329 : Int) * 2373330270625 * 2373330270625 := rfl
  have hBridge6 : (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) = N3.frac (30382935503659049195329) (5632696573464935737890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P00LogY ^ 2) = (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) := pow_two q11EdgeS001G028082P00LogY
  have hBridge8 : (q11EdgeS001G028082P00LogY ^ 2) = N3.frac (30382935503659049195329) (5632696573464935737890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30382935503659049195329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5632696573464935737890625 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G028082P00LogY ^ 2) * q11EdgeS001G028082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082P00LogY ^ 2) * q11EdgeS001G028082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082P00LogY ^ 2) * q11EdgeS001G028082P00LogH6)) = q11EdgeS001G028082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P00LogY ^ 2) 5 0 q11EdgeS001G028082P00LogH6 q11EdgeS001G028082P00LogH5 q11EdgeS001G028082P00LogH6_exact hBridge32
theorem q11EdgeS001G028082P00LogH4_exact : hsum (q11EdgeS001G028082P00LogY ^ 2) 4 2 = q11EdgeS001G028082P00LogH4 := by
  have hBridge1 : q11EdgeS001G028082P00LogY = N3.frac (174307015073) (2373330270625) := rfl
  have hInt2 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174307015073 : Int) * (174307015073 : Int) * (5632696573464935737890625 : Int) = (30382935503659049195329 : Int) * 2373330270625 * 2373330270625 := rfl
  have hBridge6 : (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) = N3.frac (30382935503659049195329) (5632696573464935737890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P00LogY ^ 2) = (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) := pow_two q11EdgeS001G028082P00LogY
  have hBridge8 : (q11EdgeS001G028082P00LogY ^ 2) = N3.frac (30382935503659049195329) (5632696573464935737890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P00LogH4 = N3.frac (62233108727647224559554836) (557636960773028638051171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61959662308114293116796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30382935503659049195329 : Int) * (1 : Int) * (61959662308114293116796875 : Int) = (30382935503659049195329 : Int) * 5632696573464935737890625 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G028082P00LogY ^ 2) * q11EdgeS001G028082P00LogH5) = N3.frac (30382935503659049195329) (61959662308114293116796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61959662308114293116796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (557636960773028638051171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61959662308114293116796875 + (30382935503659049195329 : Int) * 9) * (557636960773028638051171875 : Int) = (62233108727647224559554836 : Int) * 9 * 61959662308114293116796875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082P00LogY ^ 2) * q11EdgeS001G028082P00LogH5)) = N3.frac (62233108727647224559554836) (557636960773028638051171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (557636960773028638051171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (557636960773028638051171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62233108727647224559554836 : Int) * 557636960773028638051171875 = (62233108727647224559554836 : Int) * 557636960773028638051171875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082P00LogY ^ 2) * q11EdgeS001G028082P00LogH5)) = q11EdgeS001G028082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P00LogY ^ 2) 4 1 q11EdgeS001G028082P00LogH5 q11EdgeS001G028082P00LogH4 q11EdgeS001G028082P00LogH5_exact hBridge32
theorem q11EdgeS001G028082P00LogH3_exact : hsum (q11EdgeS001G028082P00LogY ^ 2) 3 3 = q11EdgeS001G028082P00LogH3 := by
  have hBridge1 : q11EdgeS001G028082P00LogY = N3.frac (174307015073) (2373330270625) := rfl
  have hInt2 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174307015073 : Int) * (174307015073 : Int) * (5632696573464935737890625 : Int) = (30382935503659049195329 : Int) * 2373330270625 * 2373330270625 := rfl
  have hBridge6 : (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) = N3.frac (30382935503659049195329) (5632696573464935737890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P00LogY ^ 2) = (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) := pow_two q11EdgeS001G028082P00LogY
  have hBridge8 : (q11EdgeS001G028082P00LogY ^ 2) = N3.frac (30382935503659049195329) (5632696573464935737890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P00LogH3 = N3.frac (3154235569884289339092504628333978526204851580099183) (21986998587285474345496507576825735916267852783203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P00LogH4 = N3.frac (62233108727647224559554836) (557636960773028638051171875) := rfl
  have hInt19 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (557636960773028638051171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3140999798183639192213786796689390845181121826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30382935503659049195329 : Int) * (62233108727647224559554836 : Int) * (3140999798183639192213786796689390845181121826171875 : Int) = (1890824528664306696959690234941097289104250561044 : Int) * 5632696573464935737890625 * 557636960773028638051171875 := rfl
  have hBridge23 : ((q11EdgeS001G028082P00LogY ^ 2) * q11EdgeS001G028082P00LogH4) = N3.frac (1890824528664306696959690234941097289104250561044) (3140999798183639192213786796689390845181121826171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3140999798183639192213786796689390845181121826171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21986998587285474345496507576825735916267852783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3140999798183639192213786796689390845181121826171875 + (1890824528664306696959690234941097289104250561044 : Int) * 7) * (21986998587285474345496507576825735916267852783203125 : Int) = (3154235569884289339092504628333978526204851580099183 : Int) * 7 * 3140999798183639192213786796689390845181121826171875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082P00LogY ^ 2) * q11EdgeS001G028082P00LogH4)) = N3.frac (3154235569884289339092504628333978526204851580099183) (21986998587285474345496507576825735916267852783203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21986998587285474345496507576825735916267852783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21986998587285474345496507576825735916267852783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3154235569884289339092504628333978526204851580099183 : Int) * 21986998587285474345496507576825735916267852783203125 = (3154235569884289339092504628333978526204851580099183 : Int) * 21986998587285474345496507576825735916267852783203125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082P00LogY ^ 2) * q11EdgeS001G028082P00LogH4)) = q11EdgeS001G028082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P00LogY ^ 2) 3 2 q11EdgeS001G028082P00LogH4 q11EdgeS001G028082P00LogH3 q11EdgeS001G028082P00LogH4_exact hBridge32
theorem q11EdgeS001G028082P00LogH2_exact : hsum (q11EdgeS001G028082P00LogY ^ 2) 2 4 = q11EdgeS001G028082P00LogH2 := by
  have hBridge1 : q11EdgeS001G028082P00LogY = N3.frac (174307015073) (2373330270625) := rfl
  have hInt2 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174307015073 : Int) * (174307015073 : Int) * (5632696573464935737890625 : Int) = (30382935503659049195329 : Int) * 2373330270625 * 2373330270625 := rfl
  have hBridge6 : (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) = N3.frac (30382935503659049195329) (5632696573464935737890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P00LogY ^ 2) = (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) := pow_two q11EdgeS001G028082P00LogY
  have hBridge8 : (q11EdgeS001G028082P00LogY ^ 2) = N3.frac (30382935503659049195329) (5632696573464935737890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P00LogH2 = N3.frac (24865053256559396434724307949802766961079534523970313513002619795269841956832) (123846091603381274130737297672473993883880334031424539623982727527618408203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P00LogH3 = N3.frac (3154235569884289339092504628333978526204851580099183) (21986998587285474345496507576825735916267852783203125) := rfl
  have hInt19 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21986998587285474345496507576825735916267852783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (123846091603381274130737297672473993883880334031424539623982727527618408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30382935503659049195329 : Int) * (3154235569884289339092504628333978526204851580099183 : Int) * (123846091603381274130737297672473993883880334031424539623982727527618408203125 : Int) = (95834935883141608576848415307968184303467717685405588206074289746160316207 : Int) * 5632696573464935737890625 * 21986998587285474345496507576825735916267852783203125 := rfl
  have hBridge23 : ((q11EdgeS001G028082P00LogY ^ 2) * q11EdgeS001G028082P00LogH3) = N3.frac (95834935883141608576848415307968184303467717685405588206074289746160316207) (123846091603381274130737297672473993883880334031424539623982727527618408203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (123846091603381274130737297672473993883880334031424539623982727527618408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123846091603381274130737297672473993883880334031424539623982727527618408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 123846091603381274130737297672473993883880334031424539623982727527618408203125 + (95834935883141608576848415307968184303467717685405588206074289746160316207 : Int) * 5) * (123846091603381274130737297672473993883880334031424539623982727527618408203125 : Int) = (24865053256559396434724307949802766961079534523970313513002619795269841956832 : Int) * 5 * 123846091603381274130737297672473993883880334031424539623982727527618408203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082P00LogY ^ 2) * q11EdgeS001G028082P00LogH3)) = N3.frac (24865053256559396434724307949802766961079534523970313513002619795269841956832) (123846091603381274130737297672473993883880334031424539623982727527618408203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123846091603381274130737297672473993883880334031424539623982727527618408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123846091603381274130737297672473993883880334031424539623982727527618408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24865053256559396434724307949802766961079534523970313513002619795269841956832 : Int) * 123846091603381274130737297672473993883880334031424539623982727527618408203125 = (24865053256559396434724307949802766961079534523970313513002619795269841956832 : Int) * 123846091603381274130737297672473993883880334031424539623982727527618408203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082P00LogY ^ 2) * q11EdgeS001G028082P00LogH3)) = q11EdgeS001G028082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P00LogY ^ 2) 2 3 q11EdgeS001G028082P00LogH3 q11EdgeS001G028082P00LogH2 q11EdgeS001G028082P00LogH3_exact hBridge32
theorem q11EdgeS001G028082P00LogH1_exact : hsum (q11EdgeS001G028082P00LogY ^ 2) 1 5 = q11EdgeS001G028082P00LogH1 := by
  have hBridge1 : q11EdgeS001G028082P00LogY = N3.frac (174307015073) (2373330270625) := rfl
  have hInt2 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174307015073 : Int) * (174307015073 : Int) * (5632696573464935737890625 : Int) = (30382935503659049195329 : Int) * 2373330270625 * 2373330270625 := rfl
  have hBridge6 : (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) = N3.frac (30382935503659049195329) (5632696573464935737890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P00LogY ^ 2) = (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) := pow_two q11EdgeS001G028082P00LogY
  have hBridge8 : (q11EdgeS001G028082P00LogY ^ 2) = N3.frac (30382935503659049195329) (5632696573464935737890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P00LogH1 = N3.frac (233284625246519175544593898424989889563705594100045950674724003773528930783873619671467537927031772103) (697587455811390251993065540277259968900783704140182824973647689942708563638390344567596912384033203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P00LogH2 = N3.frac (24865053256559396434724307949802766961079534523970313513002619795269841956832) (123846091603381274130737297672473993883880334031424539623982727527618408203125) := rfl
  have hInt19 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123846091603381274130737297672473993883880334031424539623982727527618408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (697587455811390251993065540277259968900783704140182824973647689942708563638390344567596912384033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30382935503659049195329 : Int) * (24865053256559396434724307949802766961079534523970313513002619795269841956832 : Int) * (697587455811390251993065540277259968900783704140182824973647689942708563638390344567596912384033203125 : Int) = (755473309389091546905384999236566596777692719985009016841440459292742904410171482268567132354037728 : Int) * 5632696573464935737890625 * 123846091603381274130737297672473993883880334031424539623982727527618408203125 := rfl
  have hBridge23 : ((q11EdgeS001G028082P00LogY ^ 2) * q11EdgeS001G028082P00LogH2) = N3.frac (755473309389091546905384999236566596777692719985009016841440459292742904410171482268567132354037728) (697587455811390251993065540277259968900783704140182824973647689942708563638390344567596912384033203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (697587455811390251993065540277259968900783704140182824973647689942708563638390344567596912384033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (697587455811390251993065540277259968900783704140182824973647689942708563638390344567596912384033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 697587455811390251993065540277259968900783704140182824973647689942708563638390344567596912384033203125 + (755473309389091546905384999236566596777692719985009016841440459292742904410171482268567132354037728 : Int) * 3) * (697587455811390251993065540277259968900783704140182824973647689942708563638390344567596912384033203125 : Int) = (233284625246519175544593898424989889563705594100045950674724003773528930783873619671467537927031772103 : Int) * 3 * 697587455811390251993065540277259968900783704140182824973647689942708563638390344567596912384033203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082P00LogY ^ 2) * q11EdgeS001G028082P00LogH2)) = N3.frac (233284625246519175544593898424989889563705594100045950674724003773528930783873619671467537927031772103) (697587455811390251993065540277259968900783704140182824973647689942708563638390344567596912384033203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (697587455811390251993065540277259968900783704140182824973647689942708563638390344567596912384033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (697587455811390251993065540277259968900783704140182824973647689942708563638390344567596912384033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (233284625246519175544593898424989889563705594100045950674724003773528930783873619671467537927031772103 : Int) * 697587455811390251993065540277259968900783704140182824973647689942708563638390344567596912384033203125 = (233284625246519175544593898424989889563705594100045950674724003773528930783873619671467537927031772103 : Int) * 697587455811390251993065540277259968900783704140182824973647689942708563638390344567596912384033203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082P00LogY ^ 2) * q11EdgeS001G028082P00LogH2)) = q11EdgeS001G028082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P00LogY ^ 2) 1 4 q11EdgeS001G028082P00LogH2 q11EdgeS001G028082P00LogH1 q11EdgeS001G028082P00LogH2_exact hBridge32
theorem q11EdgeS001G028082P00LogH0_exact : hsum (q11EdgeS001G028082P00LogY ^ 2) 0 6 = q11EdgeS001G028082P00LogH0 := by
  have hBridge1 : q11EdgeS001G028082P00LogY = N3.frac (174307015073) (2373330270625) := rfl
  have hInt2 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (174307015073 : Int) * (174307015073 : Int) * (5632696573464935737890625 : Int) = (30382935503659049195329 : Int) * 2373330270625 * 2373330270625 := rfl
  have hBridge6 : (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) = N3.frac (30382935503659049195329) (5632696573464935737890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P00LogY ^ 2) = (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) := pow_two q11EdgeS001G028082P00LogY
  have hBridge8 : (q11EdgeS001G028082P00LogY ^ 2) = N3.frac (30382935503659049195329) (5632696573464935737890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P00LogH0 = N3.frac (3936386343763800408908234653218221419899120224737975235182152047906067475339746461569208689967035424487359893795353048718310012) (3929298472040940145277859176121146785696965992115571320986790497993376315537729372748843526066586100569111295044422149658203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P00LogH1 = N3.frac (233284625246519175544593898424989889563705594100045950674724003773528930783873619671467537927031772103) (697587455811390251993065540277259968900783704140182824973647689942708563638390344567596912384033203125) := rfl
  have hInt19 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (697587455811390251993065540277259968900783704140182824973647689942708563638390344567596912384033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3929298472040940145277859176121146785696965992115571320986790497993376315537729372748843526066586100569111295044422149658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30382935503659049195329 : Int) * (233284625246519175544593898424989889563705594100045950674724003773528930783873619671467537927031772103 : Int) * (3929298472040940145277859176121146785696965992115571320986790497993376315537729372748843526066586100569111295044422149658203125 : Int) = (7087871722860263630375477097074634202154232622403914195361549912691159802017088820365163900449323918248598750930899060106887 : Int) * 5632696573464935737890625 * 697587455811390251993065540277259968900783704140182824973647689942708563638390344567596912384033203125 := rfl
  have hBridge23 : ((q11EdgeS001G028082P00LogY ^ 2) * q11EdgeS001G028082P00LogH1) = N3.frac (7087871722860263630375477097074634202154232622403914195361549912691159802017088820365163900449323918248598750930899060106887) (3929298472040940145277859176121146785696965992115571320986790497993376315537729372748843526066586100569111295044422149658203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3929298472040940145277859176121146785696965992115571320986790497993376315537729372748843526066586100569111295044422149658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3929298472040940145277859176121146785696965992115571320986790497993376315537729372748843526066586100569111295044422149658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3929298472040940145277859176121146785696965992115571320986790497993376315537729372748843526066586100569111295044422149658203125 + (7087871722860263630375477097074634202154232622403914195361549912691159802017088820365163900449323918248598750930899060106887 : Int) * 1) * (3929298472040940145277859176121146785696965992115571320986790497993376315537729372748843526066586100569111295044422149658203125 : Int) = (3936386343763800408908234653218221419899120224737975235182152047906067475339746461569208689967035424487359893795353048718310012 : Int) * 1 * 3929298472040940145277859176121146785696965992115571320986790497993376315537729372748843526066586100569111295044422149658203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082P00LogY ^ 2) * q11EdgeS001G028082P00LogH1)) = N3.frac (3936386343763800408908234653218221419899120224737975235182152047906067475339746461569208689967035424487359893795353048718310012) (3929298472040940145277859176121146785696965992115571320986790497993376315537729372748843526066586100569111295044422149658203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3929298472040940145277859176121146785696965992115571320986790497993376315537729372748843526066586100569111295044422149658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3929298472040940145277859176121146785696965992115571320986790497993376315537729372748843526066586100569111295044422149658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3936386343763800408908234653218221419899120224737975235182152047906067475339746461569208689967035424487359893795353048718310012 : Int) * 3929298472040940145277859176121146785696965992115571320986790497993376315537729372748843526066586100569111295044422149658203125 = (3936386343763800408908234653218221419899120224737975235182152047906067475339746461569208689967035424487359893795353048718310012 : Int) * 3929298472040940145277859176121146785696965992115571320986790497993376315537729372748843526066586100569111295044422149658203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082P00LogY ^ 2) * q11EdgeS001G028082P00LogH1)) = q11EdgeS001G028082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P00LogY ^ 2) 0 5 q11EdgeS001G028082P00LogH1 q11EdgeS001G028082P00LogH0 q11EdgeS001G028082P00LogH1_exact hBridge32
theorem q11EdgeS001G028082P00LogP0_exact : (q11EdgeS001G028082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G028082P00LogP0 := by
  have hBridge1 : q11EdgeS001G028082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G028082P00LogP1_exact : (q11EdgeS001G028082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G028082P00LogP1 := by
  have hBridge1 : q11EdgeS001G028082P00LogP1 = N3.frac (30382935503659049195329) (5632696573464935737890625) := rfl
  have hBridge2 : q11EdgeS001G028082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082P00LogY = N3.frac (174307015073) (2373330270625) := rfl
  have hInt4 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174307015073 : Int) * (174307015073 : Int) * (5632696573464935737890625 : Int) = (30382935503659049195329 : Int) * 2373330270625 * 2373330270625 := rfl
  have hBridge8 : (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) = N3.frac (30382935503659049195329) (5632696573464935737890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P00LogY ^ 2) = (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) := pow_two q11EdgeS001G028082P00LogY
  have hBridge10 : (q11EdgeS001G028082P00LogY ^ 2) = N3.frac (30382935503659049195329) (5632696573464935737890625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30382935503659049195329 : Int) * (5632696573464935737890625 : Int) = (30382935503659049195329 : Int) * 1 * 5632696573464935737890625 := rfl
  have hBridge15 : (q11EdgeS001G028082P00LogP0 * (q11EdgeS001G028082P00LogY ^ 2)) = N3.frac (30382935503659049195329) (5632696573464935737890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30382935503659049195329 : Int) * 5632696573464935737890625 = (30382935503659049195329 : Int) * 5632696573464935737890625 := rfl
  have hBridge19 : (q11EdgeS001G028082P00LogP0 * (q11EdgeS001G028082P00LogY ^ 2)) = q11EdgeS001G028082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P00LogY ^ 2) 0 q11EdgeS001G028082P00LogP0 q11EdgeS001G028082P00LogP1 q11EdgeS001G028082P00LogP0_exact hBridge19
theorem q11EdgeS001G028082P00LogP2_exact : (q11EdgeS001G028082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G028082P00LogP2 := by
  have hBridge1 : q11EdgeS001G028082P00LogP2 = N3.frac (923122769819505561399404457572837802395418241) (31727270688723628204179664613024149951324462890625) := rfl
  have hBridge2 : q11EdgeS001G028082P00LogP1 = N3.frac (30382935503659049195329) (5632696573464935737890625) := rfl
  have hBridge3 : q11EdgeS001G028082P00LogY = N3.frac (174307015073) (2373330270625) := rfl
  have hInt4 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174307015073 : Int) * (174307015073 : Int) * (5632696573464935737890625 : Int) = (30382935503659049195329 : Int) * 2373330270625 * 2373330270625 := rfl
  have hBridge8 : (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) = N3.frac (30382935503659049195329) (5632696573464935737890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P00LogY ^ 2) = (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) := pow_two q11EdgeS001G028082P00LogY
  have hBridge10 : (q11EdgeS001G028082P00LogY ^ 2) = N3.frac (30382935503659049195329) (5632696573464935737890625) := hBridge9.trans hBridge8
  have hInt11 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31727270688723628204179664613024149951324462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30382935503659049195329 : Int) * (30382935503659049195329 : Int) * (31727270688723628204179664613024149951324462890625 : Int) = (923122769819505561399404457572837802395418241 : Int) * 5632696573464935737890625 * 5632696573464935737890625 := rfl
  have hBridge15 : (q11EdgeS001G028082P00LogP1 * (q11EdgeS001G028082P00LogY ^ 2)) = N3.frac (923122769819505561399404457572837802395418241) (31727270688723628204179664613024149951324462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31727270688723628204179664613024149951324462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31727270688723628204179664613024149951324462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (923122769819505561399404457572837802395418241 : Int) * 31727270688723628204179664613024149951324462890625 = (923122769819505561399404457572837802395418241 : Int) * 31727270688723628204179664613024149951324462890625 := rfl
  have hBridge19 : (q11EdgeS001G028082P00LogP1 * (q11EdgeS001G028082P00LogY ^ 2)) = q11EdgeS001G028082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P00LogY ^ 2) 1 q11EdgeS001G028082P00LogP1 q11EdgeS001G028082P00LogP2 q11EdgeS001G028082P00LogP1_exact hBridge19
theorem q11EdgeS001G028082P00LogP3_exact : (q11EdgeS001G028082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G028082P00LogP3 := by
  have hBridge1 : q11EdgeS001G028082P00LogP3 = N3.frac (28047179577385135741987334883855148785803445793088443323407458596289) (178710088893768072338726259267639240813680135687481298158705234527587890625) := rfl
  have hBridge2 : q11EdgeS001G028082P00LogP2 = N3.frac (923122769819505561399404457572837802395418241) (31727270688723628204179664613024149951324462890625) := rfl
  have hBridge3 : q11EdgeS001G028082P00LogY = N3.frac (174307015073) (2373330270625) := rfl
  have hInt4 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174307015073 : Int) * (174307015073 : Int) * (5632696573464935737890625 : Int) = (30382935503659049195329 : Int) * 2373330270625 * 2373330270625 := rfl
  have hBridge8 : (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) = N3.frac (30382935503659049195329) (5632696573464935737890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P00LogY ^ 2) = (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) := pow_two q11EdgeS001G028082P00LogY
  have hBridge10 : (q11EdgeS001G028082P00LogY ^ 2) = N3.frac (30382935503659049195329) (5632696573464935737890625) := hBridge9.trans hBridge8
  have hInt11 : (31727270688723628204179664613024149951324462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178710088893768072338726259267639240813680135687481298158705234527587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (923122769819505561399404457572837802395418241 : Int) * (30382935503659049195329 : Int) * (178710088893768072338726259267639240813680135687481298158705234527587890625 : Int) = (28047179577385135741987334883855148785803445793088443323407458596289 : Int) * 31727270688723628204179664613024149951324462890625 * 5632696573464935737890625 := rfl
  have hBridge15 : (q11EdgeS001G028082P00LogP2 * (q11EdgeS001G028082P00LogY ^ 2)) = N3.frac (28047179577385135741987334883855148785803445793088443323407458596289) (178710088893768072338726259267639240813680135687481298158705234527587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (178710088893768072338726259267639240813680135687481298158705234527587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (178710088893768072338726259267639240813680135687481298158705234527587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28047179577385135741987334883855148785803445793088443323407458596289 : Int) * 178710088893768072338726259267639240813680135687481298158705234527587890625 = (28047179577385135741987334883855148785803445793088443323407458596289 : Int) * 178710088893768072338726259267639240813680135687481298158705234527587890625 := rfl
  have hBridge19 : (q11EdgeS001G028082P00LogP2 * (q11EdgeS001G028082P00LogY ^ 2)) = q11EdgeS001G028082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P00LogY ^ 2) 2 q11EdgeS001G028082P00LogP2 q11EdgeS001G028082P00LogP3 q11EdgeS001G028082P00LogP2_exact hBridge19
theorem q11EdgeS001G028082P00LogP4_exact : (q11EdgeS001G028082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G028082P00LogP4 := by
  have hBridge1 : q11EdgeS001G028082P00LogP4 = N3.frac (852155648159235847771424880815715171968048843047240188998450193522212510246648149315534081) (1006619705355541489167482742102828237952068837143120959557933174520502977833175100386142730712890625) := rfl
  have hBridge2 : q11EdgeS001G028082P00LogP3 = N3.frac (28047179577385135741987334883855148785803445793088443323407458596289) (178710088893768072338726259267639240813680135687481298158705234527587890625) := rfl
  have hBridge3 : q11EdgeS001G028082P00LogY = N3.frac (174307015073) (2373330270625) := rfl
  have hInt4 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174307015073 : Int) * (174307015073 : Int) * (5632696573464935737890625 : Int) = (30382935503659049195329 : Int) * 2373330270625 * 2373330270625 := rfl
  have hBridge8 : (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) = N3.frac (30382935503659049195329) (5632696573464935737890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P00LogY ^ 2) = (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) := pow_two q11EdgeS001G028082P00LogY
  have hBridge10 : (q11EdgeS001G028082P00LogY ^ 2) = N3.frac (30382935503659049195329) (5632696573464935737890625) := hBridge9.trans hBridge8
  have hInt11 : (178710088893768072338726259267639240813680135687481298158705234527587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1006619705355541489167482742102828237952068837143120959557933174520502977833175100386142730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28047179577385135741987334883855148785803445793088443323407458596289 : Int) * (30382935503659049195329 : Int) * (1006619705355541489167482742102828237952068837143120959557933174520502977833175100386142730712890625 : Int) = (852155648159235847771424880815715171968048843047240188998450193522212510246648149315534081 : Int) * 178710088893768072338726259267639240813680135687481298158705234527587890625 * 5632696573464935737890625 := rfl
  have hBridge15 : (q11EdgeS001G028082P00LogP3 * (q11EdgeS001G028082P00LogY ^ 2)) = N3.frac (852155648159235847771424880815715171968048843047240188998450193522212510246648149315534081) (1006619705355541489167482742102828237952068837143120959557933174520502977833175100386142730712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1006619705355541489167482742102828237952068837143120959557933174520502977833175100386142730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1006619705355541489167482742102828237952068837143120959557933174520502977833175100386142730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (852155648159235847771424880815715171968048843047240188998450193522212510246648149315534081 : Int) * 1006619705355541489167482742102828237952068837143120959557933174520502977833175100386142730712890625 = (852155648159235847771424880815715171968048843047240188998450193522212510246648149315534081 : Int) * 1006619705355541489167482742102828237952068837143120959557933174520502977833175100386142730712890625 := rfl
  have hBridge19 : (q11EdgeS001G028082P00LogP3 * (q11EdgeS001G028082P00LogY ^ 2)) = q11EdgeS001G028082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P00LogY ^ 2) 3 q11EdgeS001G028082P00LogP3 q11EdgeS001G028082P00LogP4 q11EdgeS001G028082P00LogP3_exact hBridge19
theorem q11EdgeS001G028082P00LogP5_exact : (q11EdgeS001G028082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G028082P00LogP5 := by
  have hBridge1 : q11EdgeS001G028082P00LogP5 = N3.frac (25890990097100835930819135265766624804345148388281268091797895459636869575152535825753976209147167521202925507649) (5669983365138441768077718868861683673444395371018140434324373012977455000775944260820842028956112699233926832675933837890625) := rfl
  have hBridge2 : q11EdgeS001G028082P00LogP4 = N3.frac (852155648159235847771424880815715171968048843047240188998450193522212510246648149315534081) (1006619705355541489167482742102828237952068837143120959557933174520502977833175100386142730712890625) := rfl
  have hBridge3 : q11EdgeS001G028082P00LogY = N3.frac (174307015073) (2373330270625) := rfl
  have hInt4 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174307015073 : Int) * (174307015073 : Int) * (5632696573464935737890625 : Int) = (30382935503659049195329 : Int) * 2373330270625 * 2373330270625 := rfl
  have hBridge8 : (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) = N3.frac (30382935503659049195329) (5632696573464935737890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P00LogY ^ 2) = (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) := pow_two q11EdgeS001G028082P00LogY
  have hBridge10 : (q11EdgeS001G028082P00LogY ^ 2) = N3.frac (30382935503659049195329) (5632696573464935737890625) := hBridge9.trans hBridge8
  have hInt11 : (1006619705355541489167482742102828237952068837143120959557933174520502977833175100386142730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5669983365138441768077718868861683673444395371018140434324373012977455000775944260820842028956112699233926832675933837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (852155648159235847771424880815715171968048843047240188998450193522212510246648149315534081 : Int) * (30382935503659049195329 : Int) * (5669983365138441768077718868861683673444395371018140434324373012977455000775944260820842028956112699233926832675933837890625 : Int) = (25890990097100835930819135265766624804345148388281268091797895459636869575152535825753976209147167521202925507649 : Int) * 1006619705355541489167482742102828237952068837143120959557933174520502977833175100386142730712890625 * 5632696573464935737890625 := rfl
  have hBridge15 : (q11EdgeS001G028082P00LogP4 * (q11EdgeS001G028082P00LogY ^ 2)) = N3.frac (25890990097100835930819135265766624804345148388281268091797895459636869575152535825753976209147167521202925507649) (5669983365138441768077718868861683673444395371018140434324373012977455000775944260820842028956112699233926832675933837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5669983365138441768077718868861683673444395371018140434324373012977455000775944260820842028956112699233926832675933837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5669983365138441768077718868861683673444395371018140434324373012977455000775944260820842028956112699233926832675933837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25890990097100835930819135265766624804345148388281268091797895459636869575152535825753976209147167521202925507649 : Int) * 5669983365138441768077718868861683673444395371018140434324373012977455000775944260820842028956112699233926832675933837890625 = (25890990097100835930819135265766624804345148388281268091797895459636869575152535825753976209147167521202925507649 : Int) * 5669983365138441768077718868861683673444395371018140434324373012977455000775944260820842028956112699233926832675933837890625 := rfl
  have hBridge19 : (q11EdgeS001G028082P00LogP4 * (q11EdgeS001G028082P00LogY ^ 2)) = q11EdgeS001G028082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P00LogY ^ 2) 4 q11EdgeS001G028082P00LogP4 q11EdgeS001G028082P00LogP5 q11EdgeS001G028082P00LogP4_exact hBridge19
theorem q11EdgeS001G028082P00LogP6_exact : (q11EdgeS001G028082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G028082P00LogP6 := by
  have hBridge1 : q11EdgeS001G028082P00LogP6 = N3.frac (786644282246089841563228170233999727089157738269722091564229212050506674410251848872824706336711832007205521238001451764383802284571521) (31937295872418486517309638335343864033687528529744617457256749631086929097304101898617720140317196539363567426258899928370738052763044834136962890625) := rfl
  have hBridge2 : q11EdgeS001G028082P00LogP5 = N3.frac (25890990097100835930819135265766624804345148388281268091797895459636869575152535825753976209147167521202925507649) (5669983365138441768077718868861683673444395371018140434324373012977455000775944260820842028956112699233926832675933837890625) := rfl
  have hBridge3 : q11EdgeS001G028082P00LogY = N3.frac (174307015073) (2373330270625) := rfl
  have hInt4 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (174307015073 : Int) * (174307015073 : Int) * (5632696573464935737890625 : Int) = (30382935503659049195329 : Int) * 2373330270625 * 2373330270625 := rfl
  have hBridge8 : (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) = N3.frac (30382935503659049195329) (5632696573464935737890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P00LogY ^ 2) = (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) := pow_two q11EdgeS001G028082P00LogY
  have hBridge10 : (q11EdgeS001G028082P00LogY ^ 2) = N3.frac (30382935503659049195329) (5632696573464935737890625) := hBridge9.trans hBridge8
  have hInt11 : (5669983365138441768077718868861683673444395371018140434324373012977455000775944260820842028956112699233926832675933837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31937295872418486517309638335343864033687528529744617457256749631086929097304101898617720140317196539363567426258899928370738052763044834136962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25890990097100835930819135265766624804345148388281268091797895459636869575152535825753976209147167521202925507649 : Int) * (30382935503659049195329 : Int) * (31937295872418486517309638335343864033687528529744617457256749631086929097304101898617720140317196539363567426258899928370738052763044834136962890625 : Int) = (786644282246089841563228170233999727089157738269722091564229212050506674410251848872824706336711832007205521238001451764383802284571521 : Int) * 5669983365138441768077718868861683673444395371018140434324373012977455000775944260820842028956112699233926832675933837890625 * 5632696573464935737890625 := rfl
  have hBridge15 : (q11EdgeS001G028082P00LogP5 * (q11EdgeS001G028082P00LogY ^ 2)) = N3.frac (786644282246089841563228170233999727089157738269722091564229212050506674410251848872824706336711832007205521238001451764383802284571521) (31937295872418486517309638335343864033687528529744617457256749631086929097304101898617720140317196539363567426258899928370738052763044834136962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31937295872418486517309638335343864033687528529744617457256749631086929097304101898617720140317196539363567426258899928370738052763044834136962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31937295872418486517309638335343864033687528529744617457256749631086929097304101898617720140317196539363567426258899928370738052763044834136962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (786644282246089841563228170233999727089157738269722091564229212050506674410251848872824706336711832007205521238001451764383802284571521 : Int) * 31937295872418486517309638335343864033687528529744617457256749631086929097304101898617720140317196539363567426258899928370738052763044834136962890625 = (786644282246089841563228170233999727089157738269722091564229212050506674410251848872824706336711832007205521238001451764383802284571521 : Int) * 31937295872418486517309638335343864033687528529744617457256749631086929097304101898617720140317196539363567426258899928370738052763044834136962890625 := rfl
  have hBridge19 : (q11EdgeS001G028082P00LogP5 * (q11EdgeS001G028082P00LogY ^ 2)) = q11EdgeS001G028082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P00LogY ^ 2) 5 q11EdgeS001G028082P00LogP5 q11EdgeS001G028082P00LogP6 q11EdgeS001G028082P00LogP5_exact hBridge19
def q11EdgeS001G028082P00LogPositive : QI := ⟨((843021650443 : Rat) / 549755813888), ((210755412611 : Rat) / 137438953472)⟩
theorem q11EdgeS001G028082P00LogPositive_exact : logPos q11EdgeS001G028082P00LogArgument q11EdgeS001G028082P00LogK = q11EdgeS001G028082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G028082P00LogArgument q11EdgeS001G028082P00LogK q11EdgeS001G028082P00LogDown q11EdgeS001G028082P00LogUp q11EdgeS001G028082P00LogY q11EdgeS001G028082P00LogH0 q11EdgeS001G028082P00LogP6 q11EdgeS001G028082P00LogPositive
    q11EdgeS001G028082P00LogDown_exact q11EdgeS001G028082P00LogUp_exact q11EdgeS001G028082P00LogY_exact q11EdgeS001G028082P00LogH0_exact q11EdgeS001G028082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P00LogDown = N3.frac (1273818642849) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G028082P00LogUp = N3.frac (636909321425) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G028082P00LogY = N3.frac (174307015073) (2373330270625) := rfl
  have hBridge7 : q11EdgeS001G028082P00LogH0 = N3.frac (3936386343763800408908234653218221419899120224737975235182152047906067475339746461569208689967035424487359893795353048718310012) (3929298472040940145277859176121146785696965992115571320986790497993376315537729372748843526066586100569111295044422149658203125) := rfl
  have hBridge8 : q11EdgeS001G028082P00LogP6 = N3.frac (786644282246089841563228170233999727089157738269722091564229212050506674410251848872824706336711832007205521238001451764383802284571521) (31937295872418486517309638335343864033687528529744617457256749631086929097304101898617720140317196539363567426258899928370738052763044834136962890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1273818642849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273818642848 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G028082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2373330270625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2373330270624 rfl
  have hInt15 : (0 : Int) * 2373330270625 ≤ (174307015073 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174307015073 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G028082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3929298472040940145277859176121146785696965992115571320986790497993376315537729372748843526066586100569111295044422149658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9325523006015323471071728334284240838683529177309070499514068234652798330412624644624024305875390031833552376383522641845047473907470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (174307015073 : Int) * (3936386343763800408908234653218221419899120224737975235182152047906067475339746461569208689967035424487359893795353048718310012 : Int) * (9325523006015323471071728334284240838683529177309070499514068234652798330412624644624024305875390031833552376383522641845047473907470703125 : Int) = (686139753755588117427331221172329448996607411152841396794396096914940721512200242272742474354766627609243194305762283040298966592770810876 : Int) * 2373330270625 * 3929298472040940145277859176121146785696965992115571320986790497993376315537729372748843526066586100569111295044422149658203125 := rfl
  have hBridge21 : (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogH0) = N3.frac (686139753755588117427331221172329448996607411152841396794396096914940721512200242272742474354766627609243194305762283040298966592770810876) (9325523006015323471071728334284240838683529177309070499514068234652798330412624644624024305875390031833552376383522641845047473907470703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (9325523006015323471071728334284240838683529177309070499514068234652798330412624644624024305875390031833552376383522641845047473907470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9325523006015323471071728334284240838683529177309070499514068234652798330412624644624024305875390031833552376383522641845047473907470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (686139753755588117427331221172329448996607411152841396794396096914940721512200242272742474354766627609243194305762283040298966592770810876 : Int) * (9325523006015323471071728334284240838683529177309070499514068234652798330412624644624024305875390031833552376383522641845047473907470703125 : Int) = (1372279507511176234854662442344658897993214822305682793588792193829881443024400484545484948709533255218486388611524566080597933185541621752 : Int) * 1 * 9325523006015323471071728334284240838683529177309070499514068234652798330412624644624024305875390031833552376383522641845047473907470703125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogH0)) = N3.frac (1372279507511176234854662442344658897993214822305682793588792193829881443024400484545484948709533255218486388611524566080597933185541621752) (9325523006015323471071728334284240838683529177309070499514068234652798330412624644624024305875390031833552376383522641845047473907470703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31937295872418486517309638335343864033687528529744617457256749631086929097304101898617720140317196539363567426258899928370738052763044834136962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (75797751055917662079379397697342527329504826202186201311968260972055410347404931116968970054039525036109048945028469698314916858095102725201286375522613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (174307015073 : Int) * (786644282246089841563228170233999727089157738269722091564229212050506674410251848872824706336711832007205521238001451764383802284571521 : Int) * (75797751055917662079379397697342527329504826202186201311968260972055410347404931116968970054039525036109048945028469698314916858095102725201286375522613525390625 : Int) = (137117616762558448308673794551516000366807704299455037553807187412514580133714872407201574147520027914937416635041140673090329869373859946293536033 : Int) * 2373330270625 * 31937295872418486517309638335343864033687528529744617457256749631086929097304101898617720140317196539363567426258899928370738052763044834136962890625 := rfl
  have hBridge31 : (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogP6) = N3.frac (137117616762558448308673794551516000366807704299455037553807187412514580133714872407201574147520027914937416635041140673090329869373859946293536033) (75797751055917662079379397697342527329504826202186201311968260972055410347404931116968970054039525036109048945028469698314916858095102725201286375522613525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2373330270625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (174307015073 : Int) * (174307015073 : Int) * (5632696573464935737890625 : Int) = (30382935503659049195329 : Int) * 2373330270625 * 2373330270625 := rfl
  have hBridge36 : (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) = N3.frac (30382935503659049195329) (5632696573464935737890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G028082P00LogY ^ 2) = (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogY) := pow_two q11EdgeS001G028082P00LogY
  have hBridge38 : (q11EdgeS001G028082P00LogY ^ 2) = N3.frac (30382935503659049195329) (5632696573464935737890625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5632696573464935737890625 - (30382935503659049195329 : Int) * 1) * (5632696573464935737890625 : Int) = (5602313637961276688695296 : Int) * 1 * 5632696573464935737890625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G028082P00LogY ^ 2)) = N3.frac (5602313637961276688695296) (5632696573464935737890625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (75797751055917662079379397697342527329504826202186201311968260972055410347404931116968970054039525036109048945028469698314916858095102725201286375522613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5632696573464935737890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (75388895696567514557756900028615905132045963845951713346479650056769934560930247157015266473793783770457249735431850825000000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5602313637961276688695296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (137117616762558448308673794551516000366807704299455037553807187412514580133714872407201574147520027914937416635041140673090329869373859946293536033 : Int) * 5632696573464935737890625 * (75388895696567514557756900028615905132045963845951713346479650056769934560930247157015266473793783770457249735431850825000000000000000000000000000000000000000000 : Int) = (137117616762558448308673794551516000366807704299455037553807187412514580133714872407201574147520027914937416635041140673090329869373859946293536033 : Int) * 75797751055917662079379397697342527329504826202186201311968260972055410347404931116968970054039525036109048945028469698314916858095102725201286375522613525390625 * (5602313637961276688695296 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogP6) / ((1 : Rat) - (q11EdgeS001G028082P00LogY ^ 2))) = N3.frac (137117616762558448308673794551516000366807704299455037553807187412514580133714872407201574147520027914937416635041140673090329869373859946293536033) (75388895696567514557756900028615905132045963845951713346479650056769934560930247157015266473793783770457249735431850825000000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (75388895696567514557756900028615905132045963845951713346479650056769934560930247157015266473793783770457249735431850825000000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37694447848283757278878450014307952566022981922975856673239825028384967280465123578507633236896891885228624867715925412500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (137117616762558448308673794551516000366807704299455037553807187412514580133714872407201574147520027914937416635041140673090329869373859946293536033 : Int) * (37694447848283757278878450014307952566022981922975856673239825028384967280465123578507633236896891885228624867715925412500000000000000000000000000000000000000000 : Int) = (137117616762558448308673794551516000366807704299455037553807187412514580133714872407201574147520027914937416635041140673090329869373859946293536033 : Int) * 1 * 75388895696567514557756900028615905132045963845951713346479650056769934560930247157015266473793783770457249735431850825000000000000000000000000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogP6) / ((1 : Rat) - (q11EdgeS001G028082P00LogY ^ 2)))) = N3.frac (137117616762558448308673794551516000366807704299455037553807187412514580133714872407201574147520027914937416635041140673090329869373859946293536033) (37694447848283757278878450014307952566022981922975856673239825028384967280465123578507633236896891885228624867715925412500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G028082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G028082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G028082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G028082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((636909321425 : Int) * 1099511627776 - (1273818642849 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G028082P00LogUp - q11EdgeS001G028082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1273818642849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1273818642849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1273818642849 : Int) = (1 : Int) * 1099511627776 * (1273818642849 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G028082P00LogUp - q11EdgeS001G028082P00LogDown) / q11EdgeS001G028082P00LogDown) = N3.frac (1) (1273818642849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9325523006015323471071728334284240838683529177309070499514068234652798330412624644624024305875390031833552376383522641845047473907470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (37694447848283757278878450014307952566022981922975856673239825028384967280465123578507633236896891885228624867715925412500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2902472484317849310473640651101712347583769608069140963839466527185642480595814515545087759241060675162604114814126256762500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1372279507511176234854662442344658897993214822305682793588792193829881443024400484545484948709533255218486388611524566080597933185541621752 : Int) * 37694447848283757278878450014307952566022981922975856673239825028384967280465123578507633236896891885228624867715925412500000000000000000000000000000000000000000 - (137117616762558448308673794551516000366807704299455037553807187412514580133714872407201574147520027914937416635041140673090329869373859946293536033 : Int) * 9325523006015323471071728334284240838683529177309070499514068234652798330412624644624024305875390031833552376383522641845047473907470703125) * (2902472484317849310473640651101712347583769608069140963839466527185642480595814515545087759241060675162604114814126256762500000000000000000000000000000000000000000 : Int) = (427107788890247600353584015236096880099227942709014969202121844758873128180179941071933910827726657910313708397709134160685846708168593474719146669455561220707603 : Int) * 9325523006015323471071728334284240838683529177309070499514068234652798330412624644624024305875390031833552376383522641845047473907470703125 * 37694447848283757278878450014307952566022981922975856673239825028384967280465123578507633236896891885228624867715925412500000000000000000000000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogP6) / ((1 : Rat) - (q11EdgeS001G028082P00LogY ^ 2))))) = N3.frac (427107788890247600353584015236096880099227942709014969202121844758873128180179941071933910827726657910313708397709134160685846708168593474719146669455561220707603) (2902472484317849310473640651101712347583769608069140963839466527185642480595814515545087759241060675162604114814126256762500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G028082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2902472484317849310473640651101712347583769608069140963839466527185642480595814515545087759241060675162604114814126256762500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2902472484317849310473640651101712347583769608069140963839466527185642480595814515545087759241060675162604114814126256762500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((427107788890247600353584015236096880099227942709014969202121844758873128180179941071933910827726657910313708397709134160685846708168593474719146669455561220707603 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2902472484317849310473640651101712347583769608069140963839466527185642480595814515545087759241060675162604114814126256762500000000000000000000000000000000000000000) * (2902472484317849310473640651101712347583769608069140963839466527185642480595814515545087759241060675162604114814126256762500000000000000000000000000000000000000000 : Int) = (4450789027205722253404454603183414120304202702727322228452770150658075357768925085572546952012715195831333717367715387952598096778932695839644146669455561220707603 : Int) * 2902472484317849310473640651101712347583769608069140963839466527185642480595814515545087759241060675162604114814126256762500000000000000000000000000000000000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogP6) / ((1 : Rat) - (q11EdgeS001G028082P00LogY ^ 2))))) + ((q11EdgeS001G028082P00LogK : Rat) * L2.lo)) = N3.frac (4450789027205722253404454603183414120304202702727322228452770150658075357768925085572546952012715195831333717367715387952598096778932695839644146669455561220707603) (2902472484317849310473640651101712347583769608069140963839466527185642480595814515545087759241060675162604114814126256762500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9325523006015323471071728334284240838683529177309070499514068234652798330412624644624024305875390031833552376383522641845047473907470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (37694447848283757278878450014307952566022981922975856673239825028384967280465123578507633236896891885228624867715925412500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (193498165621189954031576043406780823172251307204609397589297768479042832039720967703005850616070711677506940987608417117500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1372279507511176234854662442344658897993214822305682793588792193829881443024400484545484948709533255218486388611524566080597933185541621752 : Int) * 37694447848283757278878450014307952566022981922975856673239825028384967280465123578507633236896891885228624867715925412500000000000000000000000000000000000000000 + (137117616762558448308673794551516000366807704299455037553807187412514580133714872407201574147520027914937416635041140673090329869373859946293536033 : Int) * 9325523006015323471071728334284240838683529177309070499514068234652798330412624644624024305875390031833552376383522641845047473907470703125) * (193498165621189954031576043406780823172251307204609397589297768479042832039720967703005850616070711677506940987608417117500000000000000000000000000000000000000000 : Int) = (28473852592684581097771029949142427724239258411538097172572264055643760965802764554484966861205157796848828432133868968189842869588816625701268682925819361683779 : Int) * 9325523006015323471071728334284240838683529177309070499514068234652798330412624644624024305875390031833552376383522641845047473907470703125 * 37694447848283757278878450014307952566022981922975856673239825028384967280465123578507633236896891885228624867715925412500000000000000000000000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogP6) / ((1 : Rat) - (q11EdgeS001G028082P00LogY ^ 2))))) = N3.frac (28473852592684581097771029949142427724239258411538097172572264055643760965802764554484966861205157796848828432133868968189842869588816625701268682925819361683779) (193498165621189954031576043406780823172251307204609397589297768479042832039720967703005850616070711677506940987608417117500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (193498165621189954031576043406780823172251307204609397589297768479042832039720967703005850616070711677506940987608417117500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1273818642849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (580494496863569862094728130220342469516753921613828192767893305437128496119162903109017551848212135032520822962825251352500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((28473852592684581097771029949142427724239258411538097172572264055643760965802764554484966861205157796848828432133868968189842869588816625701268682925819361683779 : Int) * 1273818642849 + (1 : Int) * 193498165621189954031576043406780823172251307204609397589297768479042832039720967703005850616070711677506940987608417117500000000000000000000000000000000000000000) * (580494496863569862094728130220342469516753921613828192767893305437128496119162903109017551848212135032520822962825251352500000000000000000000000000000000000000000 : Int) = (85421557778509455336877820734061827815743665310721195633035169332636627545483628464453364584004409145749544790380282177069528608766449877103806048777458085051337 : Int) * 193498165621189954031576043406780823172251307204609397589297768479042832039720967703005850616070711677506940987608417117500000000000000000000000000000000000000000 * 1273818642849 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogP6) / ((1 : Rat) - (q11EdgeS001G028082P00LogY ^ 2))))) + ((q11EdgeS001G028082P00LogUp - q11EdgeS001G028082P00LogDown) / q11EdgeS001G028082P00LogDown)) = N3.frac (85421557778509455336877820734061827815743665310721195633035169332636627545483628464453364584004409145749544790380282177069528608766449877103806048777458085051337) (580494496863569862094728130220342469516753921613828192767893305437128496119162903109017551848212135032520822962825251352500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G028082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (580494496863569862094728130220342469516753921613828192767893305437128496119162903109017551848212135032520822962825251352500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (580494496863569862094728130220342469516753921613828192767893305437128496119162903109017551848212135032520822962825251352500000000000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((85421557778509455336877820734061827815743665310721195633035169332636627545483628464453364584004409145749544790380282177069528608766449877103806048777458085051337 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 580494496863569862094728130220342469516753921613828192767893305437128496119162903109017551848212135032520822962825251352500000000000000000000000000000000000000000) * (580494496863569862094728130220342469516753921613828192767893305437128496119162903109017551848212135032520822962825251352500000000000000000000000000000000000000000 : Int) = (890157805441604385948212927317252415580928073574823332422198338355704729848768443975450229813240442536171581688077957205517020268844920852793806048777458085051337 : Int) * 580494496863569862094728130220342469516753921613828192767893305437128496119162903109017551848212135032520822962825251352500000000000000000000000000000000000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogP6) / ((1 : Rat) - (q11EdgeS001G028082P00LogY ^ 2))))) + ((q11EdgeS001G028082P00LogUp - q11EdgeS001G028082P00LogDown) / q11EdgeS001G028082P00LogDown)) + ((q11EdgeS001G028082P00LogK : Rat) * L2.hi)) = N3.frac (890157805441604385948212927317252415580928073574823332422198338355704729848768443975450229813240442536171581688077957205517020268844920852793806048777458085051337) (580494496863569862094728130220342469516753921613828192767893305437128496119162903109017551848212135032520822962825251352500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2902472484317849310473640651101712347583769608069140963839466527185642480595814515545087759241060675162604114814126256762500000000000000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1686043300886 : Int) * 2902472484317849310473640651101712347583769608069140963839466527185642480595814515545087759241060675162604114814126256762500000000000000000000000000000000000000000 ≤ (4450789027205722253404454603183414120304202702727322228452770150658075357768925085572546952012715195831333717367715387952598096778932695839644146669455561220707603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 467702223162502958366471853773929581755766489439342589057490529352078722238466992336653479035508599194301864235793576148870826595038777123573137475838173069180928 rfl
  have hInt114 : (4450789027205722253404454603183414120304202702727322228452770150658075357768925085572546952012715195831333717367715387952598096778932695839644146669455561220707603 : Int) * 1099511627776 < ((1686043300886 : Int)+1) * 2902472484317849310473640651101712347583769608069140963839466527185642480595814515545087759241060675162604114814126256762500000000000000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2434770261155346352107168797327782765828003118629798374781975997833563758357347523208434280205552075968302250578332680613629173404961222876426862524161826930819071 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogP6) / ((1 : Rat) - (q11EdgeS001G028082P00LogY ^ 2))))) + ((q11EdgeS001G028082P00LogK : Rat) * L2.lo))) = N3.frac (1686043300886) 1099511627776 := root129_rdn_cert (1686043300886 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (580494496863569862094728130220342469516753921613828192767893305437128496119162903109017551848212135032520822962825251352500000000000000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1686043300888 : Int)-1) * 580494496863569862094728130220342469516753921613828192767893305437128496119162903109017551848212135032520822962825251352500000000000000000000000000000000000000000 < (890157805441604385948212927317252415580928073574823332422198338355704729848768443975450229813240442536171581688077957205517020268844920852793806048777458085051337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18750122213739995278384283633293089948953324275482149557888768118135691144234830650027710579426100287514538098325923803364066165203765981737793870407397395136511 rfl
  have hInt118 : (890157805441604385948212927317252415580928073574823332422198338355704729848768443975450229813240442536171581688077957205517020268844920852793806048777458085051337 : Int) * 1099511627776 ≤ (1686043300888 : Int) * 580494496863569862094728130220342469516753921613828192767893305437128496119162903109017551848212135032520822962825251352500000000000000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 561744374649829866816343846587049379567800597338346043210004537318992804974928072458989841268786034745006284864499327549135933834796234018262206129592602604863488 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogP6) / ((1 : Rat) - (q11EdgeS001G028082P00LogY ^ 2))))) + ((q11EdgeS001G028082P00LogUp - q11EdgeS001G028082P00LogDown) / q11EdgeS001G028082P00LogDown)) + ((q11EdgeS001G028082P00LogK : Rat) * L2.hi))) = N3.frac (1686043300888) 1099511627776 := root129_rup_cert (1686043300888 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G028082P00LogPositive.lo = N3.frac (843021650443) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G028082P00LogPositive.hi = N3.frac (210755412611) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1686043300886 : Int) * 549755813888 = (843021650443 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogP6) / ((1 : Rat) - (q11EdgeS001G028082P00LogY ^ 2))))) + ((q11EdgeS001G028082P00LogK : Rat) * L2.lo))) = q11EdgeS001G028082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1686043300888 : Int) * 137438953472 = (210755412611 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G028082P00LogY * q11EdgeS001G028082P00LogP6) / ((1 : Rat) - (q11EdgeS001G028082P00LogY ^ 2))))) + ((q11EdgeS001G028082P00LogUp - q11EdgeS001G028082P00LogDown) / q11EdgeS001G028082P00LogDown)) + ((q11EdgeS001G028082P00LogK : Rat) * L2.hi))) = q11EdgeS001G028082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G028082P00LogValue : QI := ⟨((843021650443 : Rat) / 549755813888), ((210755412611 : Rat) / 137438953472)⟩
theorem q11EdgeS001G028082P00LogValue_exact : logI q11EdgeS001G028082P00LogArgument = q11EdgeS001G028082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G028082P00LogArgument q11EdgeS001G028082P00LogK q11EdgeS001G028082P00LogPositive q11EdgeS001G028082P00LogValue q11EdgeS001G028082P00LogK_exact q11EdgeS001G028082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P00LogArgument = N3.frac (116494781208710364690570657007644243691644561) (25138462063112790426880581496135014025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25138462063112790426880581496135014025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25138462063112790426880581496135014024999999 rfl
  have hInt7 : (0 : Int) * 25138462063112790426880581496135014025000000 < (116494781208710364690570657007644243691644561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116494781208710364690570657007644243691644560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G028082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082P00LogPositive.lo = N3.frac (843021650443) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G028082P00LogPositive.hi = N3.frac (210755412611) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G028082P00LogValue.lo = N3.frac (843021650443) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G028082P00LogValue.hi = N3.frac (210755412611) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (843021650443 : Int) * 549755813888 = (843021650443 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G028082P00LogPositive.lo = q11EdgeS001G028082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (210755412611 : Int) * 137438953472 = (210755412611 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G028082P00LogPositive.hi = q11EdgeS001G028082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G028082P00AtanMagnitude : Rat := ((3592155466530638789277 : Rat) / 200707954550000000000)
def q11EdgeS001G028082P00AtanReduced : Rat := ((200707954550000000000 : Rat) / 3592155466530638789277)
def q11EdgeS001G028082P00AtanRatio : Rat := ((200707954550000000000 : Rat) / 3592155466530638789277)
def q11EdgeS001G028082P00AtanDown : Rat := ((30717034921 : Rat) / 549755813888)
def q11EdgeS001G028082P00AtanUp : Rat := ((61434069843 : Rat) / 1099511627776)
def q11EdgeS001G028082P00AtanIndex : Nat := 0
theorem q11EdgeS001G028082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G028082P00AtanArgument = q11EdgeS001G028082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G028082P00AtanArgument = N3.frac (3592155466530638789277) (200707954550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (200707954550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200707954549999999999 rfl
  have hInt5 : (0 : Int) * 200707954550000000000 ≤ (3592155466530638789277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3592155466530638789277 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G028082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G028082P00AtanMagnitude = N3.frac (3592155466530638789277) (200707954550000000000) := rfl
  have hInt8 : (200707954550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (200707954550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3592155466530638789277 : Int) * 200707954550000000000 = (3592155466530638789277 : Int) * 200707954550000000000 := rfl
  have hBridge11 : q11EdgeS001G028082P00AtanArgument = q11EdgeS001G028082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G028082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G028082P00AtanMagnitude = q11EdgeS001G028082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G028082P00AtanMagnitude = N3.frac (3592155466530638789277) (200707954550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (200707954550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200707954549999999999 rfl
  have hInt5 : (1 : Int) * 200707954550000000000 < (3592155466530638789277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3391447511980638789276 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G028082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (200707954550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3592155466530638789277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3592155466530638789277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 200707954550000000000 * (3592155466530638789277 : Int) = (200707954550000000000 : Int) * 1 * (3592155466530638789277 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G028082P00AtanMagnitude) = N3.frac (200707954550000000000) (3592155466530638789277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G028082P00AtanReduced = N3.frac (200707954550000000000) (3592155466530638789277) := rfl
  have hInt14 : (3592155466530638789277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3592155466530638789277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (200707954550000000000 : Int) * 3592155466530638789277 = (200707954550000000000 : Int) * 3592155466530638789277 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G028082P00AtanMagnitude) = q11EdgeS001G028082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G028082P00AtanIndex_exact : atIdx q11EdgeS001G028082P00AtanReduced = q11EdgeS001G028082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G028082P00AtanReduced = N3.frac (200707954550000000000) (3592155466530638789277) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3592155466530638789277 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3592155466530638789276 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (200707954550000000000 : Int) * 8 < (1 : Int) * 3592155466530638789277 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1986491830130638789276 rfl
  have hBridge13 : q11EdgeS001G028082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G028082P00AtanIndex]
theorem q11EdgeS001G028082P00AtanRatio_exact : (q11EdgeS001G028082P00AtanReduced - (q11EdgeS001G028082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G028082P00AtanReduced * ((q11EdgeS001G028082P00AtanIndex : Rat) / 4)) = q11EdgeS001G028082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G028082P00AtanReduced = N3.frac (200707954550000000000) (3592155466530638789277) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G028082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G028082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G028082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G028082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3592155466530638789277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3592155466530638789277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((200707954550000000000 : Int) * 1 - (0 : Int) * 3592155466530638789277) * (3592155466530638789277 : Int) = (200707954550000000000 : Int) * 3592155466530638789277 * 1 := rfl
  have hBridge16 : (q11EdgeS001G028082P00AtanReduced - ((q11EdgeS001G028082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (200707954550000000000) (3592155466530638789277) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3592155466530638789277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (200707954550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3592155466530638789277 * 1 := rfl
  have hBridge22 : (q11EdgeS001G028082P00AtanReduced * ((q11EdgeS001G028082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G028082P00AtanReduced * ((q11EdgeS001G028082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3592155466530638789277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3592155466530638789277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (200707954550000000000 : Int) * 1 * (3592155466530638789277 : Int) = (200707954550000000000 : Int) * 3592155466530638789277 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082P00AtanReduced - ((q11EdgeS001G028082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082P00AtanReduced * ((q11EdgeS001G028082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (200707954550000000000) (3592155466530638789277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G028082P00AtanRatio = N3.frac (200707954550000000000) (3592155466530638789277) := rfl
  have hInt35 : (3592155466530638789277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3592155466530638789277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200707954550000000000 : Int) * 3592155466530638789277 = (200707954550000000000 : Int) * 3592155466530638789277 := rfl
  have hBridge38 : ((q11EdgeS001G028082P00AtanReduced - ((q11EdgeS001G028082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082P00AtanReduced * ((q11EdgeS001G028082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G028082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G028082P00AtanDown_exact : rdn q11EdgeS001G028082P00AtanRatio = q11EdgeS001G028082P00AtanDown := by
  have hBridge1 : q11EdgeS001G028082P00AtanRatio = N3.frac (200707954550000000000) (3592155466530638789277) := rfl
  have hInt2 : 0 < (3592155466530638789277 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (61434069842 : Int) * 3592155466530638789277 ≤ (200707954550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 696568767482461315766 rfl
  have hInt4 : (200707954550000000000 : Int) * 1099511627776 < ((61434069842 : Int)+1) * 3592155466530638789277 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2895586699048177473510 rfl
  have hBridge5 : (rdn q11EdgeS001G028082P00AtanRatio) = N3.frac (61434069842) 1099511627776 := root129_rdn_cert (61434069842 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082P00AtanDown = N3.frac (30717034921) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61434069842 : Int) * 549755813888 = (30717034921 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G028082P00AtanRatio) = q11EdgeS001G028082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G028082P00AtanUp_exact : rup q11EdgeS001G028082P00AtanRatio = q11EdgeS001G028082P00AtanUp := by
  have hBridge1 : q11EdgeS001G028082P00AtanRatio = N3.frac (200707954550000000000) (3592155466530638789277) := rfl
  have hInt2 : 0 < (3592155466530638789277 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((61434069843 : Int)-1) * 3592155466530638789277 < (200707954550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 696568767482461315765 rfl
  have hInt4 : (200707954550000000000 : Int) * 1099511627776 ≤ (61434069843 : Int) * 3592155466530638789277 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2895586699048177473511 rfl
  have hBridge5 : (rup q11EdgeS001G028082P00AtanRatio) = N3.frac (61434069843) 1099511627776 := root129_rup_cert (61434069843 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082P00AtanUp = N3.frac (61434069843) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61434069843 : Int) * 1099511627776 = (61434069843 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G028082P00AtanRatio) = q11EdgeS001G028082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G028082P00AtanH0 : Rat := ((8728713055382407944482869522223091411446870419351084065921876767588445514961485054152705915807738064685861421439156966357 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G028082P00AtanH1 : Rat := ((9618961519162174039128132283130498486353387751288837244544814204748224017665364787740737426469883 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G028082P00AtanH2 : Rat := ((19089082012581889711265410462076304602576467905442824891428877964425668917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G028082P00AtanH3 : Rat := ((9021139660082281923006042178968152035606356169759 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G028082P00AtanH4 : Rat := ((3316054177831188829155815 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G028082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082P00AtanP1 : Rat := ((943536234337933476241 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G028082P00AtanP2 : Rat := ((890260625508607715144122267152326511490081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G028082P00AtanP3 : Rat := ((839993158171724926069040775031093599047228540993461701120665521 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G028082P00AtanP4 : Rat := ((792563981330977469986738317167018959621158300496159258493337409569991778914961386561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G028082P00AtanP5 : Rat := ((747812834416910690924719344134336341856990893587919675124654866808796017442100575777708579758844110197201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G028082P00AtanP6 : Rat := ((705588505775308489941589623531689240885695607201472764119666946356896986517573178768616291012857102363905228503982609958201441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G028082P00AtanH6_exact : hsum (-q11EdgeS001G028082P00AtanDown ^ 2) 6 0 = q11EdgeS001G028082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G028082P00AtanDown = N3.frac (30717034921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30717034921 : Int) * (30717034921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (943536234337933476241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P00AtanDown ^ 2) = (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) := pow_two q11EdgeS001G028082P00AtanDown
  have hBridge8 : (q11EdgeS001G028082P00AtanDown ^ 2) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P00AtanDown ^ 2)) = N3.frac (-943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G028082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G028082P00AtanH5_exact : hsum (-q11EdgeS001G028082P00AtanDown ^ 2) 5 1 = q11EdgeS001G028082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G028082P00AtanDown = N3.frac (30717034921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30717034921 : Int) * (30717034921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (943536234337933476241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P00AtanDown ^ 2) = (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) := pow_two q11EdgeS001G028082P00AtanDown
  have hBridge8 : (q11EdgeS001G028082P00AtanDown ^ 2) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P00AtanDown ^ 2)) = N3.frac (-943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-943536234337933476241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P00AtanDown ^ 2)) * q11EdgeS001G028082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082P00AtanDown ^ 2)) * q11EdgeS001G028082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082P00AtanDown ^ 2)) * q11EdgeS001G028082P00AtanH6)) = q11EdgeS001G028082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P00AtanDown ^ 2) 5 0 q11EdgeS001G028082P00AtanH6 q11EdgeS001G028082P00AtanH5 q11EdgeS001G028082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cc61b31b5182d8a5 : q11EdgeS001G028082P00AtanH4 = N3.frac (3316054177831188829155815) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G028082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P00AtanH4_exact : hsum (-q11EdgeS001G028082P00AtanDown ^ 2) 4 2 = q11EdgeS001G028082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G028082P00AtanDown = N3.frac (30717034921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30717034921 : Int) * (30717034921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (943536234337933476241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P00AtanDown ^ 2) = (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) := pow_two q11EdgeS001G028082P00AtanDown
  have hBridge8 : (q11EdgeS001G028082P00AtanDown ^ 2) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P00AtanDown ^ 2)) = N3.frac (-943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P00AtanH4 = N3.frac (3316054177831188829155815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cc61b31b5182d8a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-943536234337933476241 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-943536234337933476241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P00AtanDown ^ 2)) * q11EdgeS001G028082P00AtanH5) = N3.frac (-943536234337933476241) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-943536234337933476241 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3316054177831188829155815 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082P00AtanDown ^ 2)) * q11EdgeS001G028082P00AtanH5)) = N3.frac (3316054177831188829155815) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3316054177831188829155815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3316054177831188829155815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082P00AtanDown ^ 2)) * q11EdgeS001G028082P00AtanH5)) = q11EdgeS001G028082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P00AtanDown ^ 2) 4 1 q11EdgeS001G028082P00AtanH5 q11EdgeS001G028082P00AtanH4 q11EdgeS001G028082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_61d97e294d68d76e : q11EdgeS001G028082P00AtanH3 = N3.frac (9021139660082281923006042178968152035606356169759) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G028082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P00AtanH3_exact : hsum (-q11EdgeS001G028082P00AtanDown ^ 2) 3 3 = q11EdgeS001G028082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G028082P00AtanDown = N3.frac (30717034921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30717034921 : Int) * (30717034921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (943536234337933476241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P00AtanDown ^ 2) = (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) := pow_two q11EdgeS001G028082P00AtanDown
  have hBridge8 : (q11EdgeS001G028082P00AtanDown ^ 2) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P00AtanDown ^ 2)) = N3.frac (-943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P00AtanH3 = N3.frac (9021139660082281923006042178968152035606356169759) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_61d97e294d68d76e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P00AtanH4 = N3.frac (3316054177831188829155815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cc61b31b5182d8a5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-943536234337933476241 : Int) * (3316054177831188829155815 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3128817271811411911322531923407021216389491415 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P00AtanDown ^ 2)) * q11EdgeS001G028082P00AtanH4) = N3.frac (-3128817271811411911322531923407021216389491415) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3128817271811411911322531923407021216389491415 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9021139660082281923006042178968152035606356169759 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082P00AtanDown ^ 2)) * q11EdgeS001G028082P00AtanH4)) = N3.frac (9021139660082281923006042178968152035606356169759) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9021139660082281923006042178968152035606356169759 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9021139660082281923006042178968152035606356169759 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082P00AtanDown ^ 2)) * q11EdgeS001G028082P00AtanH4)) = q11EdgeS001G028082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P00AtanDown ^ 2) 3 2 q11EdgeS001G028082P00AtanH4 q11EdgeS001G028082P00AtanH3 q11EdgeS001G028082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3fe623be39415a35 : q11EdgeS001G028082P00AtanH2 = N3.frac (19089082012581889711265410462076304602576467905442824891428877964425668917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G028082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P00AtanH2_exact : hsum (-q11EdgeS001G028082P00AtanDown ^ 2) 2 4 = q11EdgeS001G028082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G028082P00AtanDown = N3.frac (30717034921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30717034921 : Int) * (30717034921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (943536234337933476241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P00AtanDown ^ 2) = (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) := pow_two q11EdgeS001G028082P00AtanDown
  have hBridge8 : (q11EdgeS001G028082P00AtanDown ^ 2) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P00AtanDown ^ 2)) = N3.frac (-943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P00AtanH2 = N3.frac (19089082012581889711265410462076304602576467905442824891428877964425668917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3fe623be39415a35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P00AtanH3 = N3.frac (9021139660082281923006042178968152035606356169759) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_61d97e294d68d76e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-943536234337933476241 : Int) * (9021139660082281923006042178968152035606356169759 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-8511772144310621500746557631121990323601233082697327896327836789195919 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P00AtanDown ^ 2)) * q11EdgeS001G028082P00AtanH3) = N3.frac (-8511772144310621500746557631121990323601233082697327896327836789195919) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-8511772144310621500746557631121990323601233082697327896327836789195919 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19089082012581889711265410462076304602576467905442824891428877964425668917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082P00AtanDown ^ 2)) * q11EdgeS001G028082P00AtanH3)) = N3.frac (19089082012581889711265410462076304602576467905442824891428877964425668917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19089082012581889711265410462076304602576467905442824891428877964425668917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19089082012581889711265410462076304602576467905442824891428877964425668917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082P00AtanDown ^ 2)) * q11EdgeS001G028082P00AtanH3)) = q11EdgeS001G028082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P00AtanDown ^ 2) 2 3 q11EdgeS001G028082P00AtanH3 q11EdgeS001G028082P00AtanH2 q11EdgeS001G028082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_421f48123474c19a : q11EdgeS001G028082P00AtanH1 = N3.frac (9618961519162174039128132283130498486353387751288837244544814204748224017665364787740737426469883) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G028082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P00AtanH1_exact : hsum (-q11EdgeS001G028082P00AtanDown ^ 2) 1 5 = q11EdgeS001G028082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G028082P00AtanDown = N3.frac (30717034921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30717034921 : Int) * (30717034921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (943536234337933476241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P00AtanDown ^ 2) = (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) := pow_two q11EdgeS001G028082P00AtanDown
  have hBridge8 : (q11EdgeS001G028082P00AtanDown ^ 2) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P00AtanDown ^ 2)) = N3.frac (-943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P00AtanH1 = N3.frac (9618961519162174039128132283130498486353387751288837244544814204748224017665364787740737426469883) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_421f48123474c19a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P00AtanH2 = N3.frac (19089082012581889711265410462076304602576467905442824891428877964425668917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3fe623be39415a35
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-943536234337933476241 : Int) * (19089082012581889711265410462076304602576467905442824891428877964425668917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-18011240559119496677532055251660468201783042937467244864689924293431385759009568808173551700997 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P00AtanDown ^ 2)) * q11EdgeS001G028082P00AtanH2) = N3.frac (-18011240559119496677532055251660468201783042937467244864689924293431385759009568808173551700997) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-18011240559119496677532055251660468201783042937467244864689924293431385759009568808173551700997 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9618961519162174039128132283130498486353387751288837244544814204748224017665364787740737426469883 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082P00AtanDown ^ 2)) * q11EdgeS001G028082P00AtanH2)) = N3.frac (9618961519162174039128132283130498486353387751288837244544814204748224017665364787740737426469883) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9618961519162174039128132283130498486353387751288837244544814204748224017665364787740737426469883 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9618961519162174039128132283130498486353387751288837244544814204748224017665364787740737426469883 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082P00AtanDown ^ 2)) * q11EdgeS001G028082P00AtanH2)) = q11EdgeS001G028082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P00AtanDown ^ 2) 1 4 q11EdgeS001G028082P00AtanH2 q11EdgeS001G028082P00AtanH1 q11EdgeS001G028082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_85236662339b992a : q11EdgeS001G028082P00AtanH0 = N3.frac (8728713055382407944482869522223091411446870419351084065921876767588445514961485054152705915807738064685861421439156966357) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G028082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P00AtanH0_exact : hsum (-q11EdgeS001G028082P00AtanDown ^ 2) 0 6 = q11EdgeS001G028082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G028082P00AtanDown = N3.frac (30717034921) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30717034921 : Int) * (30717034921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (943536234337933476241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P00AtanDown ^ 2) = (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) := pow_two q11EdgeS001G028082P00AtanDown
  have hBridge8 : (q11EdgeS001G028082P00AtanDown ^ 2) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P00AtanDown ^ 2)) = N3.frac (-943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P00AtanH0 = N3.frac (8728713055382407944482869522223091411446870419351084065921876767588445514961485054152705915807738064685861421439156966357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_85236662339b992a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P00AtanH1 = N3.frac (9618961519162174039128132283130498486353387751288837244544814204748224017665364787740737426469883) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_421f48123474c19a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-943536234337933476241 : Int) * (9618961519162174039128132283130498486353387751288837244544814204748224017665364787740737426469883 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-9075838730031765632130410384756385967612561267333387162336777737085745085736371034521768875540827819416401691282549803 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P00AtanDown ^ 2)) * q11EdgeS001G028082P00AtanH1) = N3.frac (-9075838730031765632130410384756385967612561267333387162336777737085745085736371034521768875540827819416401691282549803) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-9075838730031765632130410384756385967612561267333387162336777737085745085736371034521768875540827819416401691282549803 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8728713055382407944482869522223091411446870419351084065921876767588445514961485054152705915807738064685861421439156966357 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082P00AtanDown ^ 2)) * q11EdgeS001G028082P00AtanH1)) = N3.frac (8728713055382407944482869522223091411446870419351084065921876767588445514961485054152705915807738064685861421439156966357) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8728713055382407944482869522223091411446870419351084065921876767588445514961485054152705915807738064685861421439156966357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8728713055382407944482869522223091411446870419351084065921876767588445514961485054152705915807738064685861421439156966357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082P00AtanDown ^ 2)) * q11EdgeS001G028082P00AtanH1)) = q11EdgeS001G028082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P00AtanDown ^ 2) 0 5 q11EdgeS001G028082P00AtanH1 q11EdgeS001G028082P00AtanH0 q11EdgeS001G028082P00AtanH1_exact hBridge33
theorem q11EdgeS001G028082P00AtanP0_exact : (q11EdgeS001G028082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G028082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G028082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cad695ff04756587 : q11EdgeS001G028082P00AtanP1 = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G028082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P00AtanP1_exact : (q11EdgeS001G028082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G028082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G028082P00AtanP1 = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cad695ff04756587
  have hBridge2 : q11EdgeS001G028082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082P00AtanDown = N3.frac (30717034921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30717034921 : Int) * (30717034921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (943536234337933476241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P00AtanDown ^ 2) = (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) := pow_two q11EdgeS001G028082P00AtanDown
  have hBridge10 : (q11EdgeS001G028082P00AtanDown ^ 2) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (943536234337933476241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (943536234337933476241 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P00AtanP0 * (q11EdgeS001G028082P00AtanDown ^ 2)) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (943536234337933476241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (943536234337933476241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P00AtanP0 * (q11EdgeS001G028082P00AtanDown ^ 2)) = q11EdgeS001G028082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P00AtanDown ^ 2) 0 q11EdgeS001G028082P00AtanP0 q11EdgeS001G028082P00AtanP1 q11EdgeS001G028082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b00d5cc5c91a12ab : q11EdgeS001G028082P00AtanP2 = N3.frac (890260625508607715144122267152326511490081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G028082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P00AtanP2_exact : (q11EdgeS001G028082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G028082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G028082P00AtanP2 = N3.frac (890260625508607715144122267152326511490081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b00d5cc5c91a12ab
  have hBridge2 : q11EdgeS001G028082P00AtanP1 = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cad695ff04756587
  have hBridge3 : q11EdgeS001G028082P00AtanDown = N3.frac (30717034921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30717034921 : Int) * (30717034921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (943536234337933476241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P00AtanDown ^ 2) = (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) := pow_two q11EdgeS001G028082P00AtanDown
  have hBridge10 : (q11EdgeS001G028082P00AtanDown ^ 2) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (943536234337933476241 : Int) * (943536234337933476241 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (890260625508607715144122267152326511490081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P00AtanP1 * (q11EdgeS001G028082P00AtanDown ^ 2)) = N3.frac (890260625508607715144122267152326511490081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (890260625508607715144122267152326511490081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (890260625508607715144122267152326511490081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P00AtanP1 * (q11EdgeS001G028082P00AtanDown ^ 2)) = q11EdgeS001G028082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P00AtanDown ^ 2) 1 q11EdgeS001G028082P00AtanP1 q11EdgeS001G028082P00AtanP2 q11EdgeS001G028082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ac548fbf81210b87 : q11EdgeS001G028082P00AtanP3 = N3.frac (839993158171724926069040775031093599047228540993461701120665521) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G028082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P00AtanP3_exact : (q11EdgeS001G028082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G028082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G028082P00AtanP3 = N3.frac (839993158171724926069040775031093599047228540993461701120665521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ac548fbf81210b87
  have hBridge2 : q11EdgeS001G028082P00AtanP2 = N3.frac (890260625508607715144122267152326511490081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b00d5cc5c91a12ab
  have hBridge3 : q11EdgeS001G028082P00AtanDown = N3.frac (30717034921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30717034921 : Int) * (30717034921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (943536234337933476241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P00AtanDown ^ 2) = (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) := pow_two q11EdgeS001G028082P00AtanDown
  have hBridge10 : (q11EdgeS001G028082P00AtanDown ^ 2) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (890260625508607715144122267152326511490081 : Int) * (943536234337933476241 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (839993158171724926069040775031093599047228540993461701120665521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P00AtanP2 * (q11EdgeS001G028082P00AtanDown ^ 2)) = N3.frac (839993158171724926069040775031093599047228540993461701120665521) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (839993158171724926069040775031093599047228540993461701120665521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (839993158171724926069040775031093599047228540993461701120665521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P00AtanP2 * (q11EdgeS001G028082P00AtanDown ^ 2)) = q11EdgeS001G028082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P00AtanDown ^ 2) 2 q11EdgeS001G028082P00AtanP2 q11EdgeS001G028082P00AtanP3 q11EdgeS001G028082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_47e3b6a7f25a0bc1 : q11EdgeS001G028082P00AtanP4 = N3.frac (792563981330977469986738317167018959621158300496159258493337409569991778914961386561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G028082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P00AtanP4_exact : (q11EdgeS001G028082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G028082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G028082P00AtanP4 = N3.frac (792563981330977469986738317167018959621158300496159258493337409569991778914961386561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_47e3b6a7f25a0bc1
  have hBridge2 : q11EdgeS001G028082P00AtanP3 = N3.frac (839993158171724926069040775031093599047228540993461701120665521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ac548fbf81210b87
  have hBridge3 : q11EdgeS001G028082P00AtanDown = N3.frac (30717034921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30717034921 : Int) * (30717034921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (943536234337933476241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P00AtanDown ^ 2) = (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) := pow_two q11EdgeS001G028082P00AtanDown
  have hBridge10 : (q11EdgeS001G028082P00AtanDown ^ 2) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (839993158171724926069040775031093599047228540993461701120665521 : Int) * (943536234337933476241 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (792563981330977469986738317167018959621158300496159258493337409569991778914961386561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P00AtanP3 * (q11EdgeS001G028082P00AtanDown ^ 2)) = N3.frac (792563981330977469986738317167018959621158300496159258493337409569991778914961386561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (792563981330977469986738317167018959621158300496159258493337409569991778914961386561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (792563981330977469986738317167018959621158300496159258493337409569991778914961386561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P00AtanP3 * (q11EdgeS001G028082P00AtanDown ^ 2)) = q11EdgeS001G028082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P00AtanDown ^ 2) 3 q11EdgeS001G028082P00AtanP3 q11EdgeS001G028082P00AtanP4 q11EdgeS001G028082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cfe9da35cd62e215 : q11EdgeS001G028082P00AtanP5 = N3.frac (747812834416910690924719344134336341856990893587919675124654866808796017442100575777708579758844110197201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G028082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P00AtanP5_exact : (q11EdgeS001G028082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G028082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G028082P00AtanP5 = N3.frac (747812834416910690924719344134336341856990893587919675124654866808796017442100575777708579758844110197201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cfe9da35cd62e215
  have hBridge2 : q11EdgeS001G028082P00AtanP4 = N3.frac (792563981330977469986738317167018959621158300496159258493337409569991778914961386561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_47e3b6a7f25a0bc1
  have hBridge3 : q11EdgeS001G028082P00AtanDown = N3.frac (30717034921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30717034921 : Int) * (30717034921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (943536234337933476241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P00AtanDown ^ 2) = (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) := pow_two q11EdgeS001G028082P00AtanDown
  have hBridge10 : (q11EdgeS001G028082P00AtanDown ^ 2) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (792563981330977469986738317167018959621158300496159258493337409569991778914961386561 : Int) * (943536234337933476241 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (747812834416910690924719344134336341856990893587919675124654866808796017442100575777708579758844110197201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P00AtanP4 * (q11EdgeS001G028082P00AtanDown ^ 2)) = N3.frac (747812834416910690924719344134336341856990893587919675124654866808796017442100575777708579758844110197201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (747812834416910690924719344134336341856990893587919675124654866808796017442100575777708579758844110197201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (747812834416910690924719344134336341856990893587919675124654866808796017442100575777708579758844110197201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P00AtanP4 * (q11EdgeS001G028082P00AtanDown ^ 2)) = q11EdgeS001G028082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P00AtanDown ^ 2) 4 q11EdgeS001G028082P00AtanP4 q11EdgeS001G028082P00AtanP5 q11EdgeS001G028082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cfbbe42faf35435c : q11EdgeS001G028082P00AtanP6 = N3.frac (705588505775308489941589623531689240885695607201472764119666946356896986517573178768616291012857102363905228503982609958201441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G028082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P00AtanP6_exact : (q11EdgeS001G028082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G028082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G028082P00AtanP6 = N3.frac (705588505775308489941589623531689240885695607201472764119666946356896986517573178768616291012857102363905228503982609958201441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cfbbe42faf35435c
  have hBridge2 : q11EdgeS001G028082P00AtanP5 = N3.frac (747812834416910690924719344134336341856990893587919675124654866808796017442100575777708579758844110197201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cfe9da35cd62e215
  have hBridge3 : q11EdgeS001G028082P00AtanDown = N3.frac (30717034921) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30717034921 : Int) * (30717034921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (943536234337933476241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P00AtanDown ^ 2) = (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanDown) := pow_two q11EdgeS001G028082P00AtanDown
  have hBridge10 : (q11EdgeS001G028082P00AtanDown ^ 2) = N3.frac (943536234337933476241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (747812834416910690924719344134336341856990893587919675124654866808796017442100575777708579758844110197201 : Int) * (943536234337933476241 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (705588505775308489941589623531689240885695607201472764119666946356896986517573178768616291012857102363905228503982609958201441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P00AtanP5 * (q11EdgeS001G028082P00AtanDown ^ 2)) = N3.frac (705588505775308489941589623531689240885695607201472764119666946356896986517573178768616291012857102363905228503982609958201441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (705588505775308489941589623531689240885695607201472764119666946356896986517573178768616291012857102363905228503982609958201441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (705588505775308489941589623531689240885695607201472764119666946356896986517573178768616291012857102363905228503982609958201441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P00AtanP5 * (q11EdgeS001G028082P00AtanDown ^ 2)) = q11EdgeS001G028082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P00AtanDown ^ 2) 5 q11EdgeS001G028082P00AtanP5 q11EdgeS001G028082P00AtanP6 q11EdgeS001G028082P00AtanP5_exact hBridge19
def q11EdgeS001G028082P00AtanSeries : QI := ⟨((1053446591860542086860369051941462760242088229151942393226347765397304598715560719406252309604129429683344337520862659575676278469239428708511728384694793519 : Rat) / (45045 * 2 ^ 507)), ((1053446591877707662284031419039043970472513167766027717262704319350997072705074755710911626081449720978941342515457247699167286395100166391042782557732621009 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G028082P00AtanShifted : QI := ⟨((1053446591860542086860369051941462760242088229151942393226347765397304598715560719406252309604129429683344337520862659575676278469239428708511728384694793519 : Rat) / (45045 * 2 ^ 507)), ((1053446591877707662284031419039043970472513167766027717262704319350997072705074755710911626081449720978941342515457247699167286395100166391042782557732621009 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G028082P00AtanPositive : QI := ⟨((545370308314356392060878151409695931518500534707390561615632191825675065701510302727281646480072137621383762259708303702276727855555666269875527297494783544438566155569971 : Rat) / (859165191650390625 * 2 ^ 507)), ((545370308314683799430835699365294715106388511959320585085095152720653756424787775156504309185819958916233459789162336865140697467014203208688576167935225597456293005243597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G028082P00AtanValue : QI := ⟨((832869283591 : Rat) / 549755813888), ((104108660449 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_04c4895ea48d6b38 : q11EdgeS001G028082P00AtanSeries.lo = N3.frac (1053446591860542086860369051941462760242088229151942393226347765397304598715560719406252309604129429683344337520862659575676278469239428708511728384694793519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G028082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5791caab94f449d6 : q11EdgeS001G028082P00AtanSeries.hi = N3.frac (1053446591877707662284031419039043970472513167766027717262704319350997072705074755710911626081449720978941342515457247699167286395100166391042782557732621009) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G028082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P00AtanSeries_exact : atser q11EdgeS001G028082P00AtanRatio = q11EdgeS001G028082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G028082P00AtanRatio q11EdgeS001G028082P00AtanDown q11EdgeS001G028082P00AtanUp q11EdgeS001G028082P00AtanH0 q11EdgeS001G028082P00AtanP6 q11EdgeS001G028082P00AtanSeries
    q11EdgeS001G028082P00AtanDown_exact q11EdgeS001G028082P00AtanUp_exact q11EdgeS001G028082P00AtanH0_exact q11EdgeS001G028082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P00AtanDown = N3.frac (30717034921) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G028082P00AtanUp = N3.frac (61434069843) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G028082P00AtanH0 = N3.frac (8728713055382407944482869522223091411446870419351084065921876767588445514961485054152705915807738064685861421439156966357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_85236662339b992a
  have hBridge7 : q11EdgeS001G028082P00AtanP6 = N3.frac (705588505775308489941589623531689240885695607201472764119666946356896986517573178768616291012857102363905228503982609958201441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cfbbe42faf35435c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (30717034921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30717034921 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G028082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (30717034921 : Int) * (8728713055382407944482869522223091411446870419351084065921876767588445514961485054152705915807738064685861421439156966357 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (268120183737570031839748132400413284437988697807369163412128954727872881839177764378428243682509576054976562177313282612388391152797 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanH0) = N3.frac (268120183737570031839748132400413284437988697807369163412128954727872881839177764378428243682509576054976562177313282612388391152797) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30717034921 : Int) * (705588505775308489941589623531689240885695607201472764119666946356896986517573178768616291012857102363905228503982609958201441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (21673586771756361065083585716274141762405892935783937978094205414134238464059961512408562389891430073294948553891318417662796013549521161 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanP6) = N3.frac (21673586771756361065083585716274141762405892935783937978094205414134238464059961512408562389891430073294948553891318417662796013549521161) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (21673586771756361065083585716274141762405892935783937978094205414134238464059961512408562389891430073294948553891318417662796013549521161 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (21673586771756361065083585716274141762405892935783937978094205414134238464059961512408562389891430073294948553891318417662796013549521161 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanP6) / (13 : Rat)) = N3.frac (21673586771756361065083585716274141762405892935783937978094205414134238464059961512408562389891430073294948553891318417662796013549521161) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((268120183737570031839748132400413284437988697807369163412128954727872881839177764378428243682509576054976562177313282612388391152797 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (21673586771756361065083585716274141762405892935783937978094205414134238464059961512408562389891430073294948553891318417662796013549521161 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1053446591860542086860369051941462760242088229151942393226347765397304598715560719406252309604129429683344337520862659575676278469239428708511728384694793519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanH0) - ((q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanP6) / (13 : Rat))) = N3.frac (1053446591860542086860369051941462760242088229151942393226347765397304598715560719406252309604129429683344337520862659575676278469239428708511728384694793519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((268120183737570031839748132400413284437988697807369163412128954727872881839177764378428243682509576054976562177313282612388391152797 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (21673586771756361065083585716274141762405892935783937978094205414134238464059961512408562389891430073294948553891318417662796013549521161 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1053446591860542237058325380213044941271337242931744806699185810379994786908404239356524865539662710674681699468473067509669756936076063111688102282876439249 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanH0) + ((q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanP6) / (13 : Rat))) = N3.frac (1053446591860542237058325380213044941271337242931744806699185810379994786908404239356524865539662710674681699468473067509669756936076063111688102282876439249) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((61434069843 : Int) * 549755813888 - (30717034921 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G028082P00AtanUp - q11EdgeS001G028082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1053446591860542237058325380213044941271337242931744806699185810379994786908404239356524865539662710674681699468473067509669756936076063111688102282876439249 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1053446591877707662284031419039043970472513167766027717262704319350997072705074755710911626081449720978941342515457247699167286395100166391042782557732621009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanH0) + ((q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G028082P00AtanUp - q11EdgeS001G028082P00AtanDown)) = N3.frac (1053446591877707662284031419039043970472513167766027717262704319350997072705074755710911626081449720978941342515457247699167286395100166391042782557732621009) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G028082P00AtanSeries.lo = N3.frac (1053446591860542086860369051941462760242088229151942393226347765397304598715560719406252309604129429683344337520862659575676278469239428708511728384694793519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_04c4895ea48d6b38
  have hBridge52 : q11EdgeS001G028082P00AtanSeries.hi = N3.frac (1053446591877707662284031419039043970472513167766027717262704319350997072705074755710911626081449720978941342515457247699167286395100166391042782557732621009) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5791caab94f449d6
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1053446591860542086860369051941462760242088229151942393226347765397304598715560719406252309604129429683344337520862659575676278469239428708511728384694793519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1053446591860542086860369051941462760242088229151942393226347765397304598715560719406252309604129429683344337520862659575676278469239428708511728384694793519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanH0) - ((q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanP6) / (13 : Rat))) = q11EdgeS001G028082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1053446591877707662284031419039043970472513167766027717262704319350997072705074755710911626081449720978941342515457247699167286395100166391042782557732621009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1053446591877707662284031419039043970472513167766027717262704319350997072705074755710911626081449720978941342515457247699167286395100166391042782557732621009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanH0) + ((q11EdgeS001G028082P00AtanDown * q11EdgeS001G028082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G028082P00AtanUp - q11EdgeS001G028082P00AtanDown)) = q11EdgeS001G028082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bb49d3c20dcaa50b : q11EdgeS001G028082P00AtanShifted.lo = N3.frac (1053446591860542086860369051941462760242088229151942393226347765397304598715560719406252309604129429683344337520862659575676278469239428708511728384694793519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G028082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_086411265cceedd4 : q11EdgeS001G028082P00AtanShifted.hi = N3.frac (1053446591877707662284031419039043970472513167766027717262704319350997072705074755710911626081449720978941342515457247699167286395100166391042782557732621009) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G028082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P00AtanShifted_exact : atanS q11EdgeS001G028082P00AtanReduced = q11EdgeS001G028082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G028082P00AtanReduced q11EdgeS001G028082P00AtanRatio q11EdgeS001G028082P00AtanIndex q11EdgeS001G028082P00AtanSeries q11EdgeS001G028082P00AtanShifted
    q11EdgeS001G028082P00AtanIndex_exact q11EdgeS001G028082P00AtanRatio_exact q11EdgeS001G028082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P00AtanSeries.lo = N3.frac (1053446591860542086860369051941462760242088229151942393226347765397304598715560719406252309604129429683344337520862659575676278469239428708511728384694793519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_04c4895ea48d6b38
  have hBridge5 : q11EdgeS001G028082P00AtanSeries.hi = N3.frac (1053446591877707662284031419039043970472513167766027717262704319350997072705074755710911626081449720978941342515457247699167286395100166391042782557732621009) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5791caab94f449d6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1053446591860542086860369051941462760242088229151942393226347765397304598715560719406252309604129429683344337520862659575676278469239428708511728384694793519 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1053446591860542086860369051941462760242088229151942393226347765397304598715560719406252309604129429683344337520862659575676278469239428708511728384694793519 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G028082P00AtanSeries.lo) = N3.frac (1053446591860542086860369051941462760242088229151942393226347765397304598715560719406252309604129429683344337520862659575676278469239428708511728384694793519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1053446591877707662284031419039043970472513167766027717262704319350997072705074755710911626081449720978941342515457247699167286395100166391042782557732621009 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1053446591877707662284031419039043970472513167766027717262704319350997072705074755710911626081449720978941342515457247699167286395100166391042782557732621009 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G028082P00AtanSeries.hi) = N3.frac (1053446591877707662284031419039043970472513167766027717262704319350997072705074755710911626081449720978941342515457247699167286395100166391042782557732621009) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G028082P00AtanShifted.lo = N3.frac (1053446591860542086860369051941462760242088229151942393226347765397304598715560719406252309604129429683344337520862659575676278469239428708511728384694793519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb49d3c20dcaa50b
  have hBridge17 : q11EdgeS001G028082P00AtanShifted.hi = N3.frac (1053446591877707662284031419039043970472513167766027717262704319350997072705074755710911626081449720978941342515457247699167286395100166391042782557732621009) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_086411265cceedd4
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1053446591860542086860369051941462760242088229151942393226347765397304598715560719406252309604129429683344337520862659575676278469239428708511728384694793519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1053446591860542086860369051941462760242088229151942393226347765397304598715560719406252309604129429683344337520862659575676278469239428708511728384694793519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G028082P00AtanSeries.lo) = q11EdgeS001G028082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1053446591877707662284031419039043970472513167766027717262704319350997072705074755710911626081449720978941342515457247699167286395100166391042782557732621009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1053446591877707662284031419039043970472513167766027717262704319350997072705074755710911626081449720978941342515457247699167286395100166391042782557732621009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G028082P00AtanSeries.hi) = q11EdgeS001G028082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G028082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_aa2ba47c913a840e : q11EdgeS001G028082P00AtanPositive.lo = N3.frac (545370308314356392060878151409695931518500534707390561615632191825675065701510302727281646480072137621383762259708303702276727855555666269875527297494783544438566155569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G028082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f5d6c02eecf471ac : q11EdgeS001G028082P00AtanPositive.hi = N3.frac (545370308314683799430835699365294715106388511959320585085095152720653756424787775156504309185819958916233459789162336865140697467014203208688576167935225597456293005243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G028082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P00AtanPositive_exact : atanP q11EdgeS001G028082P00AtanMagnitude = q11EdgeS001G028082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G028082P00AtanMagnitude q11EdgeS001G028082P00AtanReduced q11EdgeS001G028082P00AtanShifted q11EdgeS001G028082P00AtanPositive
    q11EdgeS001G028082P00AtanReduced_exact q11EdgeS001G028082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P00AtanMagnitude = N3.frac (3592155466530638789277) (200707954550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (200707954550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200707954549999999999 rfl
  have hInt7 : (1 : Int) * 200707954550000000000 < (3592155466530638789277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3391447511980638789276 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G028082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G028082P00AtanShifted.lo = N3.frac (1053446591860542086860369051941462760242088229151942393226347765397304598715560719406252309604129429683344337520862659575676278469239428708511728384694793519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb49d3c20dcaa50b
  have hBridge24 : q11EdgeS001G028082P00AtanShifted.hi = N3.frac (1053446591877707662284031419039043970472513167766027717262704319350997072705074755710911626081449720978941342515457247699167286395100166391042782557732621009) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_086411265cceedd4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1053446591877707662284031419039043970472513167766027717262704319350997072705074755710911626081449720978941342515457247699167286395100166391042782557732621009 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (545370308314356392060878151409695931518500534707390561615632191825675065701510302727281646480072137621383762259708303702276727855555666269875527297494783544438566155569971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082P00AtanShifted.hi) = N3.frac (545370308314356392060878151409695931518500534707390561615632191825675065701510302727281646480072137621383762259708303702276727855555666269875527297494783544438566155569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1053446591860542086860369051941462760242088229151942393226347765397304598715560719406252309604129429683344337520862659575676278469239428708511728384694793519 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (545370308314683799430835699365294715106388511959320585085095152720653756424787775156504309185819958916233459789162336865140697467014203208688576167935225597456293005243597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082P00AtanShifted.lo) = N3.frac (545370308314683799430835699365294715106388511959320585085095152720653756424787775156504309185819958916233459789162336865140697467014203208688576167935225597456293005243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G028082P00AtanPositive.lo = N3.frac (545370308314356392060878151409695931518500534707390561615632191825675065701510302727281646480072137621383762259708303702276727855555666269875527297494783544438566155569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa2ba47c913a840e
  have hBridge46 : q11EdgeS001G028082P00AtanPositive.hi = N3.frac (545370308314683799430835699365294715106388511959320585085095152720653756424787775156504309185819958916233459789162336865140697467014203208688576167935225597456293005243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5d6c02eecf471ac
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (545370308314356392060878151409695931518500534707390561615632191825675065701510302727281646480072137621383762259708303702276727855555666269875527297494783544438566155569971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (545370308314356392060878151409695931518500534707390561615632191825675065701510302727281646480072137621383762259708303702276727855555666269875527297494783544438566155569971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082P00AtanShifted.hi) = q11EdgeS001G028082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (545370308314683799430835699365294715106388511959320585085095152720653756424787775156504309185819958916233459789162336865140697467014203208688576167935225597456293005243597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (545370308314683799430835699365294715106388511959320585085095152720653756424787775156504309185819958916233459789162336865140697467014203208688576167935225597456293005243597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082P00AtanShifted.lo) = q11EdgeS001G028082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G028082P00AtanValue_exact : atanI q11EdgeS001G028082P00AtanArgument = q11EdgeS001G028082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G028082P00AtanArgument q11EdgeS001G028082P00AtanMagnitude q11EdgeS001G028082P00AtanPositive q11EdgeS001G028082P00AtanValue
    q11EdgeS001G028082P00AtanMagnitude_exact q11EdgeS001G028082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P00AtanArgument = N3.frac (3592155466530638789277) (200707954550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (200707954550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200707954549999999999 rfl
  have hInt7 : (0 : Int) * 200707954550000000000 ≤ (3592155466530638789277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3592155466530638789277 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G028082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082P00AtanPositive.lo = N3.frac (545370308314356392060878151409695931518500534707390561615632191825675065701510302727281646480072137621383762259708303702276727855555666269875527297494783544438566155569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa2ba47c913a840e
  have hBridge10 : q11EdgeS001G028082P00AtanPositive.hi = N3.frac (545370308314683799430835699365294715106388511959320585085095152720653756424787775156504309185819958916233459789162336865140697467014203208688576167935225597456293005243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5d6c02eecf471ac
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1665738567182 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (545370308314356392060878151409695931518500534707390561615632191825675065701510302727281646480072137621383762259708303702276727855555666269875527297494783544438566155569971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 301829240638859920569070862729522175024613408150311757878658834912619307598356780154427194134924722171192227497891234341544276376072215480374545343540305742201263275114496 rfl
  have hInt13 : (545370308314356392060878151409695931518500534707390561615632191825675065701510302727281646480072137621383762259708303702276727855555666269875527297494783544438566155569971 : Int) * 1099511627776 < ((1665738567182 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 58155817790538786791144298143522756156047336390727923376895021717972359537992256282869928201062467181497447029759994658968886028980048997377367559934894257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G028082P00AtanPositive.lo) = N3.frac (1665738567182) 1099511627776 := root129_rdn_cert (1665738567182 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1665738567184 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (545370308314683799430835699365294715106388511959320585085095152720653756424787775156504309185819958916233459789162336865140697467014203208688576167935225597456293005243597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 301832392497343805886855217340740670053592006164375238801759000266112124827578565662925575064684508689752260439088946896805325096779427890031204214589247210190240871350271 rfl
  have hInt17 : (545370308314683799430835699365294715106388511959320585085095152720653756424787775156504309185819958916233459789162336865140697467014203208688576167935225597456293005243597 : Int) * 1099511627776 ≤ (1665738567184 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 58152665932054901473359943532304261127068738376664442453794856364479542308770470774371547271302680662937414088562282103707837308272836587720708688885952789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G028082P00AtanPositive.hi) = N3.frac (1665738567184) 1099511627776 := root129_rup_cert (1665738567184 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G028082P00AtanValue.lo = N3.frac (832869283591) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G028082P00AtanValue.hi = N3.frac (104108660449) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1665738567182 : Int) * 549755813888 = (832869283591 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G028082P00AtanPositive.lo) = q11EdgeS001G028082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1665738567184 : Int) * 68719476736 = (104108660449 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G028082P00AtanPositive.hi) = q11EdgeS001G028082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G028082P00 : EV := ⟨⟨((-351243600933 : Rat) / 1099511627776), ((-175621800465 : Rat) / 549755813888)⟩, ⟨((843021650443 : Rat) / 1099511627776), ((210755412611 : Rat) / 274877906944)⟩, ⟨((832869283591 : Rat) / 549755813888), ((104108660449 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS001G028082P00AtU_exact : edge q11EdgeS001G028082P00U q11EdgeS001G028082Y = q11EdgeS001G028082P00 := by
  refine q11Edge082_exact q11EdgeS001G028082P00U q11EdgeS001G028082Y q11EdgeS001G028082P00LogArgument q11EdgeS001G028082P00AtanArgument q11EdgeS001G028082P00LogValue q11EdgeS001G028082P00AtanValue q11EdgeS001G028082P00
    q11EdgeS001G028082P00LogArgument_exact q11EdgeS001G028082P00AtanArgument_exact q11EdgeS001G028082P00LogValue_exact q11EdgeS001G028082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P00U = N3.frac (10776466399591916367831) (5013827087476470845000) := rfl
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
  have hInt18 : (0 : Int) * 5013827087476470845000 ≤ (10776466399591916367831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10776466399591916367831 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G028082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002765417495294169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002765417495294168 rfl
  have hInt22 : (0 : Int) * 1002765417495294169 ≤ (120424772730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120424772730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G028082P00LogValue.lo = N3.frac (843021650443) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G028082P00LogValue.hi = N3.frac (210755412611) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (843021650443 : Int) * (1099511627776 : Int) = (843021650443 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P00LogValue.lo) = N3.frac (843021650443) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (210755412611 : Int) * (274877906944 : Int) = (210755412611 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P00LogValue.hi) = N3.frac (210755412611) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G028082P00AtanValue.lo = N3.frac (832869283591) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G028082P00AtanValue.hi = N3.frac (104108660449) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((843021650443 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-256489977333 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P00LogValue.lo) - (1 : Rat)) = N3.frac (-256489977333) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5512761182338655602885756190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10776466399591916367831 : Int) * (-256489977333 : Int) * (5512761182338655602885756190720000 : Int) = (-2764055622561166749635004880374723 : Int) * 5013827087476470845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P00LogValue.lo) - (1 : Rat))) = N3.frac (-2764055622561166749635004880374723) (5512761182338655602885756190720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4306844673702074689754497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (120424772730000000 : Int) * (832869283591 : Int) * (4306844673702074689754497024 : Int) = (783578860861281978698671875 : Int) * 1002765417495294169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G028082Y * q11EdgeS001G028082P00AtanValue.lo) = N3.frac (783578860861281978698671875) (4306844673702074689754497024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5512761182338655602885756190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4306844673702074689754497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5512761182338655602885756190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2764055622561166749635004880374723 : Int) * 4306844673702074689754497024 + (783578860861281978698671875 : Int) * 5512761182338655602885756190720000) * (5512761182338655602885756190720000 : Int) = (-1761074680658725816900704880374723 : Int) * 5512761182338655602885756190720000 * 4306844673702074689754497024 := rfl
  have hBridge57 : ((q11EdgeS001G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P00AtanValue.lo)) = N3.frac (-1761074680658725816900704880374723) (5512761182338655602885756190720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((210755412611 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-64122494333 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P00LogValue.hi) - (1 : Rat)) = N3.frac (-64122494333) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1378190295584663900721439047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10776466399591916367831 : Int) * (-64122494333 : Int) * (1378190295584663900721439047680000 : Int) = (-691013905637597570808853241001723 : Int) * 5013827087476470845000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P00LogValue.hi) - (1 : Rat))) = N3.frac (-691013905637597570808853241001723) (1378190295584663900721439047680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538355584212759336219312128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (120424772730000000 : Int) * (104108660449 : Int) * (538355584212759336219312128 : Int) = (97947357607777849654453125 : Int) * 1002765417495294169 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS001G028082Y * q11EdgeS001G028082P00AtanValue.hi) = N3.frac (97947357607777849654453125) (538355584212759336219312128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1378190295584663900721439047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538355584212759336219312128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1378190295584663900721439047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-691013905637597570808853241001723 : Int) * 538355584212759336219312128 + (97947357607777849654453125 : Int) * 1378190295584663900721439047680000) * (1378190295584663900721439047680000 : Int) = (-440268670161686275693453241001723 : Int) * 1378190295584663900721439047680000 * 538355584212759336219312128 := rfl
  have hBridge77 : ((q11EdgeS001G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P00AtanValue.hi)) = N3.frac (-440268670161686275693453241001723) (1378190295584663900721439047680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5512761182338655602885756190720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-351243600933 : Int) * 5512761182338655602885756190720000 ≤ (-1761074680658725816900704880374723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2116989361159716260590875366653952 rfl
  have hInt80 : (-1761074680658725816900704880374723 : Int) * 1099511627776 < ((-351243600933 : Int)+1) * 5512761182338655602885756190720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3395771821178939342294880824066047 rfl
  have hBridge81 : (rdn ((q11EdgeS001G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P00AtanValue.lo))) = N3.frac (-351243600933) 1099511627776 := root129_rdn_cert (-351243600933 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1378190295584663900721439047680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-351243600930 : Int)-1) * 1378190295584663900721439047680000 < (-440268670161686275693453241001723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1066100372015063659007320839421951 rfl
  have hInt84 : (-440268670161686275693453241001723 : Int) * 1099511627776 ≤ (-351243600930 : Int) * 1378190295584663900721439047680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 312089923569600241714118208258048 rfl
  have hBridge85 : (rup ((q11EdgeS001G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P00AtanValue.hi))) = N3.frac (-351243600930) 1099511627776 := root129_rup_cert (-351243600930 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G028082P00.g.lo = N3.frac (-351243600933) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-351243600933 : Int) * 1099511627776 = (-351243600933 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P00AtanValue.lo))) = q11EdgeS001G028082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G028082P00.g.hi = N3.frac (-175621800465) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-351243600930 : Int) * 549755813888 = (-175621800465 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P00AtanValue.hi))) = q11EdgeS001G028082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G028082P00.l.lo = N3.frac (843021650443) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (843021650443 : Int) * 1099511627776 = (843021650443 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P00LogValue.lo) = q11EdgeS001G028082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G028082P00.l.hi = N3.frac (210755412611) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (210755412611 : Int) * 274877906944 = (210755412611 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P00LogValue.hi) = q11EdgeS001G028082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G028082P00.a.lo = N3.frac (832869283591) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (832869283591 : Int) * 549755813888 = (832869283591 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G028082P00AtanValue.lo = q11EdgeS001G028082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G028082P00.a.hi = N3.frac (104108660449) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (104108660449 : Int) * 68719476736 = (104108660449 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS001G028082P00AtanValue.hi = q11EdgeS001G028082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G028082P00_exact : edge (q11EdgeS001G028082X - pinnedEdge 0) q11EdgeS001G028082Y = q11EdgeS001G028082P00 := by
  rw [q11EdgeS001G028082P00U_exact]
  exact q11EdgeS001G028082P00AtU_exact

end Li2Lean.P0.Q11Data
end
