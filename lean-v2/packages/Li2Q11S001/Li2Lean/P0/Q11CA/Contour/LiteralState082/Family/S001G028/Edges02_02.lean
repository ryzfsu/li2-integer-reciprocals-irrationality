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
def q11EdgeS001G028082P02U : Rat := ((9523009627722798656581 : Rat) / 5013827087476470845000)
def q11EdgeS001G028082P02LogArgument : Rat := ((91050265516877920050851997708529298374609561 : Rat) / 25138462063112790426880581496135014025000000)
def q11EdgeS001G028082P02AtanArgument : Rat := ((9523009627722798656581 : Rat) / 602123863650000000000)
theorem q11EdgeS001G028082P02U_exact : q11EdgeS001G028082X - pinnedEdge 2 = q11EdgeS001G028082P02U := by
  have hBridge1 : q11EdgeS001G028082X = N3.frac (12029923171461034079081) (5013827087476470845000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029923171461034079081 : Int) * 32 - (16 : Int) * 5013827087476470845000) * (5013827087476470845000 : Int) = (9523009627722798656581 : Int) * 5013827087476470845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G028082X - pinnedEdge 2) = N3.frac (9523009627722798656581) (5013827087476470845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G028082P02U = N3.frac (9523009627722798656581) (5013827087476470845000) := rfl
  have hInt9 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9523009627722798656581 : Int) * 5013827087476470845000 = (9523009627722798656581 : Int) * 5013827087476470845000 := rfl
  have hBridge12 : (q11EdgeS001G028082X - pinnedEdge 2) = q11EdgeS001G028082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G028082P02LogArgument_exact : q11EdgeS001G028082P02U ^ 2 + q11EdgeS001G028082Y ^ 2 = q11EdgeS001G028082P02LogArgument := by
  have hBridge1 : q11EdgeS001G028082P02U = N3.frac (9523009627722798656581) (5013827087476470845000) := rfl
  have hInt2 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9523009627722798656581 : Int) * (9523009627722798656581 : Int) * (25138462063112790426880581496135014025000000 : Int) = (90687712369701116259529497708529298374609561 : Int) * 5013827087476470845000 * 5013827087476470845000 := rfl
  have hBridge6 : (q11EdgeS001G028082P02U * q11EdgeS001G028082P02U) = N3.frac (90687712369701116259529497708529298374609561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P02U ^ 2) = (q11EdgeS001G028082P02U * q11EdgeS001G028082P02U) := pow_two q11EdgeS001G028082P02U
  have hBridge8 : (q11EdgeS001G028082P02U ^ 2) = N3.frac (90687712369701116259529497708529298374609561) (25138462063112790426880581496135014025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90687712369701116259529497708529298374609561 : Int) * 1005538482524511617075223259845400561 + (14502125887072151652900000000000000 : Int) * 25138462063112790426880581496135014025000000) * (25138462063112790426880581496135014025000000 : Int) = (91050265516877920050851997708529298374609561 : Int) * 25138462063112790426880581496135014025000000 * 1005538482524511617075223259845400561 := rfl
  have hBridge21 : ((q11EdgeS001G028082P02U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = N3.frac (91050265516877920050851997708529298374609561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G028082P02LogArgument = N3.frac (91050265516877920050851997708529298374609561) (25138462063112790426880581496135014025000000) := rfl
  have hInt23 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91050265516877920050851997708529298374609561 : Int) * 25138462063112790426880581496135014025000000 = (91050265516877920050851997708529298374609561 : Int) * 25138462063112790426880581496135014025000000 := rfl
  have hBridge26 : ((q11EdgeS001G028082P02U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = q11EdgeS001G028082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G028082P02AtanArgument_exact : q11EdgeS001G028082P02U / q11EdgeS001G028082Y = q11EdgeS001G028082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G028082P02U = N3.frac (9523009627722798656581) (5013827087476470845000) := rfl
  have hBridge2 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (120424772730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9523009627722798656581 : Int) * 1002765417495294169 * (602123863650000000000 : Int) = (9523009627722798656581 : Int) * 5013827087476470845000 * (120424772730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G028082P02U / q11EdgeS001G028082Y) = N3.frac (9523009627722798656581) (602123863650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G028082P02AtanArgument = N3.frac (9523009627722798656581) (602123863650000000000) := rfl
  have hInt10 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9523009627722798656581 : Int) * 602123863650000000000 = (9523009627722798656581 : Int) * 602123863650000000000 := rfl
  have hBridge13 : (q11EdgeS001G028082P02U / q11EdgeS001G028082Y) = q11EdgeS001G028082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G028082P02LogK : Int := 2
def q11EdgeS001G028082P02LogDown : Rat := ((62224635971 : Rat) / 68719476736)
def q11EdgeS001G028082P02LogUp : Rat := ((995594175537 : Rat) / 1099511627776)
def q11EdgeS001G028082P02LogY : Rat := ((-6494840765 : Rat) / 130944112707)
theorem q11EdgeS001G028082P02LogK_exact : logRed q11EdgeS001G028082P02LogArgument = q11EdgeS001G028082P02LogK := by
  have hBridge1 : q11EdgeS001G028082P02LogArgument = N3.frac (91050265516877920050851997708529298374609561) (25138462063112790426880581496135014025000000) := rfl
  have hInt2 : (25138462063112790426880581496135014025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7460190069175599753879927450674677680328041 : Int) * 91050265516877920050851997708529298374609561 + (-27020439233692136641690104172952602907829191 : Int) * 25138462063112790426880581496135014025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G028082P02LogArgument.num = (91050265516877920050851997708529298374609561 : Int) ∧ q11EdgeS001G028082P02LogArgument.den = (25138462063112790426880581496135014025000000 : Nat) := N3.canonical hInt2 (7460190069175599753879927450674677680328041) (-27020439233692136641690104172952602907829191) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91050265516877920050851997708529298374609561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91050265516877920050851997708529298374609561 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91050265516877920050851997708529298374609561 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (91050265516877920050851997708529298374609561 : Int) * 1 * (100553848252451161707522325984540056100000000 : Int) = (91050265516877920050851997708529298374609561 : Int) * 25138462063112790426880581496135014025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G028082P02LogArgument / pow2z (2 : Int)) = N3.frac (91050265516877920050851997708529298374609561) (100553848252451161707522325984540056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (91050265516877920050851997708529298374609561 : Int) * 3 ≤ (4 : Int) * 100553848252451161707522325984540056100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129064596459170886677533310812572329276171317 rfl
  have hBridge42 : (q11EdgeS001G028082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100553848252451161707522325984540056100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100553848252451161707522325984540056099999999 rfl
  have hInt45 : (2 : Int) * 100553848252451161707522325984540056100000000 ≤ (91050265516877920050851997708529298374609561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72043100045731436737511341156507782923828683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G028082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G028082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G028082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91050265516877920050851997708529298374609561 : Int) - (Nat.log2 25138462063112790426880581496135014025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G028082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G028082P02LogDown_exact : rdn (q11EdgeS001G028082P02LogArgument / pow2z q11EdgeS001G028082P02LogK) = q11EdgeS001G028082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G028082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G028082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P02LogArgument = N3.frac (91050265516877920050851997708529298374609561) (25138462063112790426880581496135014025000000) := rfl
  have hInt10 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100553848252451161707522325984540056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91050265516877920050851997708529298374609561 : Int) * 1 * (100553848252451161707522325984540056100000000 : Int) = (91050265516877920050851997708529298374609561 : Int) * 25138462063112790426880581496135014025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P02LogArgument / pow2z q11EdgeS001G028082P02LogK) = N3.frac (91050265516877920050851997708529298374609561) (100553848252451161707522325984540056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100553848252451161707522325984540056100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (995594175536 : Int) * 100553848252451161707522325984540056100000000 ≤ (91050265516877920050851997708529298374609561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28275145279364588275284219807461873962766336 rfl
  have hInt18 : (91050265516877920050851997708529298374609561 : Int) * 1099511627776 < ((995594175536 : Int)+1) * 100553848252451161707522325984540056100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72278702973086573432238106177078182137233663 rfl
  have hBridge19 : (rdn (q11EdgeS001G028082P02LogArgument / pow2z q11EdgeS001G028082P02LogK)) = N3.frac (995594175536) 1099511627776 := root129_rdn_cert (995594175536 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082P02LogDown = N3.frac (62224635971) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (995594175536 : Int) * 68719476736 = (62224635971 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G028082P02LogArgument / pow2z q11EdgeS001G028082P02LogK)) = q11EdgeS001G028082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082P02LogUp_exact : rup (q11EdgeS001G028082P02LogArgument / pow2z q11EdgeS001G028082P02LogK) = q11EdgeS001G028082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G028082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G028082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P02LogArgument = N3.frac (91050265516877920050851997708529298374609561) (25138462063112790426880581496135014025000000) := rfl
  have hInt10 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100553848252451161707522325984540056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91050265516877920050851997708529298374609561 : Int) * 1 * (100553848252451161707522325984540056100000000 : Int) = (91050265516877920050851997708529298374609561 : Int) * 25138462063112790426880581496135014025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P02LogArgument / pow2z q11EdgeS001G028082P02LogK) = N3.frac (91050265516877920050851997708529298374609561) (100553848252451161707522325984540056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100553848252451161707522325984540056100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((995594175537 : Int)-1) * 100553848252451161707522325984540056100000000 < (91050265516877920050851997708529298374609561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28275145279364588275284219807461873962766335 rfl
  have hInt18 : (91050265516877920050851997708529298374609561 : Int) * 1099511627776 ≤ (995594175537 : Int) * 100553848252451161707522325984540056100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72278702973086573432238106177078182137233664 rfl
  have hBridge19 : (rup (q11EdgeS001G028082P02LogArgument / pow2z q11EdgeS001G028082P02LogK)) = N3.frac (995594175537) 1099511627776 := root129_rup_cert (995594175537 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082P02LogUp = N3.frac (995594175537) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (995594175537 : Int) * 1099511627776 = (995594175537 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G028082P02LogArgument / pow2z q11EdgeS001G028082P02LogK)) = q11EdgeS001G028082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082P02LogY_exact : logCoordinate q11EdgeS001G028082P02LogDown = q11EdgeS001G028082P02LogY := by
  have hBridge1 : q11EdgeS001G028082P02LogDown = N3.frac (62224635971) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((62224635971 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-6494840765 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS001G028082P02LogDown - (1 : Rat)) = N3.frac (-6494840765) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((62224635971 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (130944112707 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS001G028082P02LogDown + (1 : Rat)) = N3.frac (130944112707) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-6494840765 : Int) * 68719476736 * (130944112707 : Int) = (-6494840765 : Int) * 68719476736 * (130944112707 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G028082P02LogDown - (1 : Rat)) / (q11EdgeS001G028082P02LogDown + (1 : Rat))) = N3.frac (-6494840765) (130944112707) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G028082P02LogDown = ((q11EdgeS001G028082P02LogDown - (1 : Rat)) / (q11EdgeS001G028082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G028082P02LogDown = N3.frac (-6494840765) (130944112707) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G028082P02LogY = N3.frac (-6494840765) (130944112707) := rfl
  have hInt23 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-6494840765 : Int) * 130944112707 = (-6494840765 : Int) * 130944112707 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G028082P02LogDown = q11EdgeS001G028082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G028082P02LogH0 : Rat := ((5438607639740772063525142212331472266129858277725209012237998808103510549408821924718159977204693177861541490188 : Rat) / 5434144744156492536645523201117804304675072247863529282585860111684769697168170860621305414964923457729303918913)
def q11EdgeS001G028082P02LogH1 : Rat := ((105798548701662146597426902702214472717292753142671451445689839251746364164073750482793139 : Rat) / 316927005925600226825324543707836406572067336158841072889658604008505564093547427508716537)
def q11EdgeS001G028082P02LogH2 : Rat := ((18516174049645312203626518296388496238846341736185562819239188817888 : Rat) / 92418155766806430654460670120936634297550433250126889662380959952565)
def q11EdgeS001G028082P02LogH3 : Rat := ((1080058357927344291419681638228576129464037837 : Rat) / 7545940546499124612594550227497265600631094559)
def q11EdgeS001G028082P02LogH4 : Rat := ((6999615325478631837532 : Rat) / 62869989059619569182113)
def q11EdgeS001G028082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082P02LogP1 : Rat := ((42182956562705785225 : Rat) / 17146360652623518867849)
def q11EdgeS001G028082P02LogP2 : Rat := ((1779401824371123074821050925683828300625 : Rat) / 293997683629836023867320138733659698725886801)
def q11EdgeS001G028082P02LogP3 : Rat := ((75060429865046513149311450704176086613450871487267983265625 : Rat) / 5040990314553078035697854733869270961684569086370557617948052361049)
def q11EdgeS001G028082P02LogP4 : Rat := ((3166270852575281128667865318182016414444671124598563585506289800985675375390625 : Rat) / 86434637979709152770543057374864474519654728043320292606270528365956062934603843866013601)
def q11EdgeS001G028082P02LogP5 : Rat := ((133562665839944496871630682262973410493953342447339422874732595687635732630439658273628281728515625 : Rat) / 1482039475679043419085142691213946628547746976690053440705234575914028099227682961987628749535888215744355614249)
def q11EdgeS001G028082P02LogP6 : Rat := ((5634068131525566512188387000717486893025305005805321868533691756482059921891114119191200414352248734499405039306640625 : Rat) / 25411583351417940637983959201599482795521485665641495253430943977610033250321779173343107613564150144964246599729885399756583452380401)
theorem q11EdgeS001G028082P02LogH6_exact : hsum (q11EdgeS001G028082P02LogY ^ 2) 6 0 = q11EdgeS001G028082P02LogH6 := by
  have hBridge1 : q11EdgeS001G028082P02LogY = N3.frac (-6494840765) (130944112707) := rfl
  have hInt2 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6494840765 : Int) * (-6494840765 : Int) * (17146360652623518867849 : Int) = (42182956562705785225 : Int) * 130944112707 * 130944112707 := rfl
  have hBridge6 : (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) = N3.frac (42182956562705785225) (17146360652623518867849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P02LogY ^ 2) = (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) := pow_two q11EdgeS001G028082P02LogY
  have hBridge8 : (q11EdgeS001G028082P02LogY ^ 2) = N3.frac (42182956562705785225) (17146360652623518867849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G028082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G028082P02LogH5_exact : hsum (q11EdgeS001G028082P02LogY ^ 2) 5 1 = q11EdgeS001G028082P02LogH5 := by
  have hBridge1 : q11EdgeS001G028082P02LogY = N3.frac (-6494840765) (130944112707) := rfl
  have hInt2 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6494840765 : Int) * (-6494840765 : Int) * (17146360652623518867849 : Int) = (42182956562705785225 : Int) * 130944112707 * 130944112707 := rfl
  have hBridge6 : (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) = N3.frac (42182956562705785225) (17146360652623518867849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P02LogY ^ 2) = (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) := pow_two q11EdgeS001G028082P02LogY
  have hBridge8 : (q11EdgeS001G028082P02LogY ^ 2) = N3.frac (42182956562705785225) (17146360652623518867849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42182956562705785225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 17146360652623518867849 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G028082P02LogY ^ 2) * q11EdgeS001G028082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082P02LogY ^ 2) * q11EdgeS001G028082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082P02LogY ^ 2) * q11EdgeS001G028082P02LogH6)) = q11EdgeS001G028082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P02LogY ^ 2) 5 0 q11EdgeS001G028082P02LogH6 q11EdgeS001G028082P02LogH5 q11EdgeS001G028082P02LogH6_exact hBridge32
theorem q11EdgeS001G028082P02LogH4_exact : hsum (q11EdgeS001G028082P02LogY ^ 2) 4 2 = q11EdgeS001G028082P02LogH4 := by
  have hBridge1 : q11EdgeS001G028082P02LogY = N3.frac (-6494840765) (130944112707) := rfl
  have hInt2 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6494840765 : Int) * (-6494840765 : Int) * (17146360652623518867849 : Int) = (42182956562705785225 : Int) * 130944112707 * 130944112707 := rfl
  have hBridge6 : (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) = N3.frac (42182956562705785225) (17146360652623518867849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P02LogY ^ 2) = (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) := pow_two q11EdgeS001G028082P02LogY
  have hBridge8 : (q11EdgeS001G028082P02LogY ^ 2) = N3.frac (42182956562705785225) (17146360652623518867849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P02LogH4 = N3.frac (6999615325478631837532) (62869989059619569182113) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (188609967178858707546339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42182956562705785225 : Int) * (1 : Int) * (188609967178858707546339 : Int) = (42182956562705785225 : Int) * 17146360652623518867849 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G028082P02LogY ^ 2) * q11EdgeS001G028082P02LogH5) = N3.frac (42182956562705785225) (188609967178858707546339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (188609967178858707546339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62869989059619569182113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 188609967178858707546339 + (42182956562705785225 : Int) * 9) * (62869989059619569182113 : Int) = (6999615325478631837532 : Int) * 9 * 188609967178858707546339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082P02LogY ^ 2) * q11EdgeS001G028082P02LogH5)) = N3.frac (6999615325478631837532) (62869989059619569182113) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62869989059619569182113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62869989059619569182113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6999615325478631837532 : Int) * 62869989059619569182113 = (6999615325478631837532 : Int) * 62869989059619569182113 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082P02LogY ^ 2) * q11EdgeS001G028082P02LogH5)) = q11EdgeS001G028082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P02LogY ^ 2) 4 1 q11EdgeS001G028082P02LogH5 q11EdgeS001G028082P02LogH4 q11EdgeS001G028082P02LogH5_exact hBridge32
theorem q11EdgeS001G028082P02LogH3_exact : hsum (q11EdgeS001G028082P02LogY ^ 2) 3 3 = q11EdgeS001G028082P02LogH3 := by
  have hBridge1 : q11EdgeS001G028082P02LogY = N3.frac (-6494840765) (130944112707) := rfl
  have hInt2 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6494840765 : Int) * (-6494840765 : Int) * (17146360652623518867849 : Int) = (42182956562705785225 : Int) * 130944112707 * 130944112707 := rfl
  have hBridge6 : (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) = N3.frac (42182956562705785225) (17146360652623518867849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P02LogY ^ 2) = (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) := pow_two q11EdgeS001G028082P02LogY
  have hBridge8 : (q11EdgeS001G028082P02LogY ^ 2) = N3.frac (42182956562705785225) (17146360652623518867849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P02LogH3 = N3.frac (1080058357927344291419681638228576129464037837) (7545940546499124612594550227497265600631094559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P02LogH4 = N3.frac (6999615325478631837532) (62869989059619569182113) := rfl
  have hInt19 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62869989059619569182113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1077991506642732087513507175356752228661584937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42182956562705785225 : Int) * (6999615325478631837532 : Int) * (1077991506642732087513507175356752228661584937 : Int) = (295264469230314843739208981689128686064700 : Int) * 17146360652623518867849 * 62869989059619569182113 := rfl
  have hBridge23 : ((q11EdgeS001G028082P02LogY ^ 2) * q11EdgeS001G028082P02LogH4) = N3.frac (295264469230314843739208981689128686064700) (1077991506642732087513507175356752228661584937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1077991506642732087513507175356752228661584937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7545940546499124612594550227497265600631094559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1077991506642732087513507175356752228661584937 + (295264469230314843739208981689128686064700 : Int) * 7) * (7545940546499124612594550227497265600631094559 : Int) = (1080058357927344291419681638228576129464037837 : Int) * 7 * 1077991506642732087513507175356752228661584937 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082P02LogY ^ 2) * q11EdgeS001G028082P02LogH4)) = N3.frac (1080058357927344291419681638228576129464037837) (7545940546499124612594550227497265600631094559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7545940546499124612594550227497265600631094559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7545940546499124612594550227497265600631094559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1080058357927344291419681638228576129464037837 : Int) * 7545940546499124612594550227497265600631094559 = (1080058357927344291419681638228576129464037837 : Int) * 7545940546499124612594550227497265600631094559 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082P02LogY ^ 2) * q11EdgeS001G028082P02LogH4)) = q11EdgeS001G028082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P02LogY ^ 2) 3 2 q11EdgeS001G028082P02LogH4 q11EdgeS001G028082P02LogH3 q11EdgeS001G028082P02LogH4_exact hBridge32
theorem q11EdgeS001G028082P02LogH2_exact : hsum (q11EdgeS001G028082P02LogY ^ 2) 2 4 = q11EdgeS001G028082P02LogH2 := by
  have hBridge1 : q11EdgeS001G028082P02LogY = N3.frac (-6494840765) (130944112707) := rfl
  have hInt2 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6494840765 : Int) * (-6494840765 : Int) * (17146360652623518867849 : Int) = (42182956562705785225 : Int) * 130944112707 * 130944112707 := rfl
  have hBridge6 : (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) = N3.frac (42182956562705785225) (17146360652623518867849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P02LogY ^ 2) = (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) := pow_two q11EdgeS001G028082P02LogY
  have hBridge8 : (q11EdgeS001G028082P02LogY ^ 2) = N3.frac (42182956562705785225) (17146360652623518867849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P02LogH2 = N3.frac (18516174049645312203626518296388496238846341736185562819239188817888) (92418155766806430654460670120936634297550433250126889662380959952565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P02LogH3 = N3.frac (1080058357927344291419681638228576129464037837) (7545940546499124612594550227497265600631094559) := rfl
  have hInt19 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7545940546499124612594550227497265600631094559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18483631153361286130892134024187326859510086650025377932476191990513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42182956562705785225 : Int) * (1080058357927344291419681638228576129464037837 : Int) * (18483631153361286130892134024187326859510086650025377932476191990513 : Int) = (6508579256805214546876854440233875867251017232036977352599365475 : Int) * 17146360652623518867849 * 7545940546499124612594550227497265600631094559 := rfl
  have hBridge23 : ((q11EdgeS001G028082P02LogY ^ 2) * q11EdgeS001G028082P02LogH3) = N3.frac (6508579256805214546876854440233875867251017232036977352599365475) (18483631153361286130892134024187326859510086650025377932476191990513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18483631153361286130892134024187326859510086650025377932476191990513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (92418155766806430654460670120936634297550433250126889662380959952565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18483631153361286130892134024187326859510086650025377932476191990513 + (6508579256805214546876854440233875867251017232036977352599365475 : Int) * 5) * (92418155766806430654460670120936634297550433250126889662380959952565 : Int) = (18516174049645312203626518296388496238846341736185562819239188817888 : Int) * 5 * 18483631153361286130892134024187326859510086650025377932476191990513 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082P02LogY ^ 2) * q11EdgeS001G028082P02LogH3)) = N3.frac (18516174049645312203626518296388496238846341736185562819239188817888) (92418155766806430654460670120936634297550433250126889662380959952565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92418155766806430654460670120936634297550433250126889662380959952565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92418155766806430654460670120936634297550433250126889662380959952565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18516174049645312203626518296388496238846341736185562819239188817888 : Int) * 92418155766806430654460670120936634297550433250126889662380959952565 = (18516174049645312203626518296388496238846341736185562819239188817888 : Int) * 92418155766806430654460670120936634297550433250126889662380959952565 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082P02LogY ^ 2) * q11EdgeS001G028082P02LogH3)) = q11EdgeS001G028082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P02LogY ^ 2) 2 3 q11EdgeS001G028082P02LogH3 q11EdgeS001G028082P02LogH2 q11EdgeS001G028082P02LogH3_exact hBridge32
theorem q11EdgeS001G028082P02LogH1_exact : hsum (q11EdgeS001G028082P02LogY ^ 2) 1 5 = q11EdgeS001G028082P02LogH1 := by
  have hBridge1 : q11EdgeS001G028082P02LogY = N3.frac (-6494840765) (130944112707) := rfl
  have hInt2 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6494840765 : Int) * (-6494840765 : Int) * (17146360652623518867849 : Int) = (42182956562705785225 : Int) * 130944112707 * 130944112707 := rfl
  have hBridge6 : (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) = N3.frac (42182956562705785225) (17146360652623518867849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P02LogY ^ 2) = (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) := pow_two q11EdgeS001G028082P02LogY
  have hBridge8 : (q11EdgeS001G028082P02LogY ^ 2) = N3.frac (42182956562705785225) (17146360652623518867849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P02LogH1 = N3.frac (105798548701662146597426902702214472717292753142671451445689839251746364164073750482793139) (316927005925600226825324543707836406572067336158841072889658604008505564093547427508716537) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P02LogH2 = N3.frac (18516174049645312203626518296388496238846341736185562819239188817888) (92418155766806430654460670120936634297550433250126889662380959952565) := rfl
  have hInt19 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92418155766806430654460670120936634297550433250126889662380959952565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (316927005925600226825324543707836406572067336158841072889658604008505564093547427508716537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42182956562705785225 : Int) * (18516174049645312203626518296388496238846341736185562819239188817888 : Int) * (316927005925600226825324543707836406572067336158841072889658604008505564093547427508716537 : Int) = (156213393128737655652054799602337193270307756391093815803637915577842799557941313220960 : Int) * 17146360652623518867849 * 92418155766806430654460670120936634297550433250126889662380959952565 := rfl
  have hBridge23 : ((q11EdgeS001G028082P02LogY ^ 2) * q11EdgeS001G028082P02LogH2) = N3.frac (156213393128737655652054799602337193270307756391093815803637915577842799557941313220960) (316927005925600226825324543707836406572067336158841072889658604008505564093547427508716537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (316927005925600226825324543707836406572067336158841072889658604008505564093547427508716537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (316927005925600226825324543707836406572067336158841072889658604008505564093547427508716537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 316927005925600226825324543707836406572067336158841072889658604008505564093547427508716537 + (156213393128737655652054799602337193270307756391093815803637915577842799557941313220960 : Int) * 3) * (316927005925600226825324543707836406572067336158841072889658604008505564093547427508716537 : Int) = (105798548701662146597426902702214472717292753142671451445689839251746364164073750482793139 : Int) * 3 * 316927005925600226825324543707836406572067336158841072889658604008505564093547427508716537 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082P02LogY ^ 2) * q11EdgeS001G028082P02LogH2)) = N3.frac (105798548701662146597426902702214472717292753142671451445689839251746364164073750482793139) (316927005925600226825324543707836406572067336158841072889658604008505564093547427508716537) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (316927005925600226825324543707836406572067336158841072889658604008505564093547427508716537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (316927005925600226825324543707836406572067336158841072889658604008505564093547427508716537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (105798548701662146597426902702214472717292753142671451445689839251746364164073750482793139 : Int) * 316927005925600226825324543707836406572067336158841072889658604008505564093547427508716537 = (105798548701662146597426902702214472717292753142671451445689839251746364164073750482793139 : Int) * 316927005925600226825324543707836406572067336158841072889658604008505564093547427508716537 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082P02LogY ^ 2) * q11EdgeS001G028082P02LogH2)) = q11EdgeS001G028082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P02LogY ^ 2) 1 4 q11EdgeS001G028082P02LogH2 q11EdgeS001G028082P02LogH1 q11EdgeS001G028082P02LogH2_exact hBridge32
theorem q11EdgeS001G028082P02LogH0_exact : hsum (q11EdgeS001G028082P02LogY ^ 2) 0 6 = q11EdgeS001G028082P02LogH0 := by
  have hBridge1 : q11EdgeS001G028082P02LogY = N3.frac (-6494840765) (130944112707) := rfl
  have hInt2 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6494840765 : Int) * (-6494840765 : Int) * (17146360652623518867849 : Int) = (42182956562705785225 : Int) * 130944112707 * 130944112707 := rfl
  have hBridge6 : (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) = N3.frac (42182956562705785225) (17146360652623518867849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P02LogY ^ 2) = (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) := pow_two q11EdgeS001G028082P02LogY
  have hBridge8 : (q11EdgeS001G028082P02LogY ^ 2) = N3.frac (42182956562705785225) (17146360652623518867849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P02LogH0 = N3.frac (5438607639740772063525142212331472266129858277725209012237998808103510549408821924718159977204693177861541490188) (5434144744156492536645523201117804304675072247863529282585860111684769697168170860621305414964923457729303918913) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P02LogH1 = N3.frac (105798548701662146597426902702214472717292753142671451445689839251746364164073750482793139) (316927005925600226825324543707836406572067336158841072889658604008505564093547427508716537) := rfl
  have hInt19 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (316927005925600226825324543707836406572067336158841072889658604008505564093547427508716537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5434144744156492536645523201117804304675072247863529282585860111684769697168170860621305414964923457729303918913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42182956562705785225 : Int) * (105798548701662146597426902702214472717292753142671451445689839251746364164073750482793139 : Int) * (5434144744156492536645523201117804304675072247863529282585860111684769697168170860621305414964923457729303918913 : Int) = (4462895584279526879619011213667961454786029861679729652138696418740852240651064096854562239769720132237571275 : Int) * 17146360652623518867849 * 316927005925600226825324543707836406572067336158841072889658604008505564093547427508716537 := rfl
  have hBridge23 : ((q11EdgeS001G028082P02LogY ^ 2) * q11EdgeS001G028082P02LogH1) = N3.frac (4462895584279526879619011213667961454786029861679729652138696418740852240651064096854562239769720132237571275) (5434144744156492536645523201117804304675072247863529282585860111684769697168170860621305414964923457729303918913) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5434144744156492536645523201117804304675072247863529282585860111684769697168170860621305414964923457729303918913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5434144744156492536645523201117804304675072247863529282585860111684769697168170860621305414964923457729303918913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5434144744156492536645523201117804304675072247863529282585860111684769697168170860621305414964923457729303918913 + (4462895584279526879619011213667961454786029861679729652138696418740852240651064096854562239769720132237571275 : Int) * 1) * (5434144744156492536645523201117804304675072247863529282585860111684769697168170860621305414964923457729303918913 : Int) = (5438607639740772063525142212331472266129858277725209012237998808103510549408821924718159977204693177861541490188 : Int) * 1 * 5434144744156492536645523201117804304675072247863529282585860111684769697168170860621305414964923457729303918913 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082P02LogY ^ 2) * q11EdgeS001G028082P02LogH1)) = N3.frac (5438607639740772063525142212331472266129858277725209012237998808103510549408821924718159977204693177861541490188) (5434144744156492536645523201117804304675072247863529282585860111684769697168170860621305414964923457729303918913) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5434144744156492536645523201117804304675072247863529282585860111684769697168170860621305414964923457729303918913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5434144744156492536645523201117804304675072247863529282585860111684769697168170860621305414964923457729303918913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5438607639740772063525142212331472266129858277725209012237998808103510549408821924718159977204693177861541490188 : Int) * 5434144744156492536645523201117804304675072247863529282585860111684769697168170860621305414964923457729303918913 = (5438607639740772063525142212331472266129858277725209012237998808103510549408821924718159977204693177861541490188 : Int) * 5434144744156492536645523201117804304675072247863529282585860111684769697168170860621305414964923457729303918913 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082P02LogY ^ 2) * q11EdgeS001G028082P02LogH1)) = q11EdgeS001G028082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P02LogY ^ 2) 0 5 q11EdgeS001G028082P02LogH1 q11EdgeS001G028082P02LogH0 q11EdgeS001G028082P02LogH1_exact hBridge32
theorem q11EdgeS001G028082P02LogP0_exact : (q11EdgeS001G028082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G028082P02LogP0 := by
  have hBridge1 : q11EdgeS001G028082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G028082P02LogP1_exact : (q11EdgeS001G028082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G028082P02LogP1 := by
  have hBridge1 : q11EdgeS001G028082P02LogP1 = N3.frac (42182956562705785225) (17146360652623518867849) := rfl
  have hBridge2 : q11EdgeS001G028082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082P02LogY = N3.frac (-6494840765) (130944112707) := rfl
  have hInt4 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6494840765 : Int) * (-6494840765 : Int) * (17146360652623518867849 : Int) = (42182956562705785225 : Int) * 130944112707 * 130944112707 := rfl
  have hBridge8 : (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) = N3.frac (42182956562705785225) (17146360652623518867849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P02LogY ^ 2) = (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) := pow_two q11EdgeS001G028082P02LogY
  have hBridge10 : (q11EdgeS001G028082P02LogY ^ 2) = N3.frac (42182956562705785225) (17146360652623518867849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (42182956562705785225 : Int) * (17146360652623518867849 : Int) = (42182956562705785225 : Int) * 1 * 17146360652623518867849 := rfl
  have hBridge15 : (q11EdgeS001G028082P02LogP0 * (q11EdgeS001G028082P02LogY ^ 2)) = N3.frac (42182956562705785225) (17146360652623518867849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42182956562705785225 : Int) * 17146360652623518867849 = (42182956562705785225 : Int) * 17146360652623518867849 := rfl
  have hBridge19 : (q11EdgeS001G028082P02LogP0 * (q11EdgeS001G028082P02LogY ^ 2)) = q11EdgeS001G028082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P02LogY ^ 2) 0 q11EdgeS001G028082P02LogP0 q11EdgeS001G028082P02LogP1 q11EdgeS001G028082P02LogP0_exact hBridge19
theorem q11EdgeS001G028082P02LogP2_exact : (q11EdgeS001G028082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G028082P02LogP2 := by
  have hBridge1 : q11EdgeS001G028082P02LogP2 = N3.frac (1779401824371123074821050925683828300625) (293997683629836023867320138733659698725886801) := rfl
  have hBridge2 : q11EdgeS001G028082P02LogP1 = N3.frac (42182956562705785225) (17146360652623518867849) := rfl
  have hBridge3 : q11EdgeS001G028082P02LogY = N3.frac (-6494840765) (130944112707) := rfl
  have hInt4 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6494840765 : Int) * (-6494840765 : Int) * (17146360652623518867849 : Int) = (42182956562705785225 : Int) * 130944112707 * 130944112707 := rfl
  have hBridge8 : (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) = N3.frac (42182956562705785225) (17146360652623518867849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P02LogY ^ 2) = (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) := pow_two q11EdgeS001G028082P02LogY
  have hBridge10 : (q11EdgeS001G028082P02LogY ^ 2) = N3.frac (42182956562705785225) (17146360652623518867849) := hBridge9.trans hBridge8
  have hInt11 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (293997683629836023867320138733659698725886801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42182956562705785225 : Int) * (42182956562705785225 : Int) * (293997683629836023867320138733659698725886801 : Int) = (1779401824371123074821050925683828300625 : Int) * 17146360652623518867849 * 17146360652623518867849 := rfl
  have hBridge15 : (q11EdgeS001G028082P02LogP1 * (q11EdgeS001G028082P02LogY ^ 2)) = N3.frac (1779401824371123074821050925683828300625) (293997683629836023867320138733659698725886801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (293997683629836023867320138733659698725886801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (293997683629836023867320138733659698725886801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1779401824371123074821050925683828300625 : Int) * 293997683629836023867320138733659698725886801 = (1779401824371123074821050925683828300625 : Int) * 293997683629836023867320138733659698725886801 := rfl
  have hBridge19 : (q11EdgeS001G028082P02LogP1 * (q11EdgeS001G028082P02LogY ^ 2)) = q11EdgeS001G028082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P02LogY ^ 2) 1 q11EdgeS001G028082P02LogP1 q11EdgeS001G028082P02LogP2 q11EdgeS001G028082P02LogP1_exact hBridge19
theorem q11EdgeS001G028082P02LogP3_exact : (q11EdgeS001G028082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G028082P02LogP3 := by
  have hBridge1 : q11EdgeS001G028082P02LogP3 = N3.frac (75060429865046513149311450704176086613450871487267983265625) (5040990314553078035697854733869270961684569086370557617948052361049) := rfl
  have hBridge2 : q11EdgeS001G028082P02LogP2 = N3.frac (1779401824371123074821050925683828300625) (293997683629836023867320138733659698725886801) := rfl
  have hBridge3 : q11EdgeS001G028082P02LogY = N3.frac (-6494840765) (130944112707) := rfl
  have hInt4 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6494840765 : Int) * (-6494840765 : Int) * (17146360652623518867849 : Int) = (42182956562705785225 : Int) * 130944112707 * 130944112707 := rfl
  have hBridge8 : (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) = N3.frac (42182956562705785225) (17146360652623518867849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P02LogY ^ 2) = (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) := pow_two q11EdgeS001G028082P02LogY
  have hBridge10 : (q11EdgeS001G028082P02LogY ^ 2) = N3.frac (42182956562705785225) (17146360652623518867849) := hBridge9.trans hBridge8
  have hInt11 : (293997683629836023867320138733659698725886801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5040990314553078035697854733869270961684569086370557617948052361049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1779401824371123074821050925683828300625 : Int) * (42182956562705785225 : Int) * (5040990314553078035697854733869270961684569086370557617948052361049 : Int) = (75060429865046513149311450704176086613450871487267983265625 : Int) * 293997683629836023867320138733659698725886801 * 17146360652623518867849 := rfl
  have hBridge15 : (q11EdgeS001G028082P02LogP2 * (q11EdgeS001G028082P02LogY ^ 2)) = N3.frac (75060429865046513149311450704176086613450871487267983265625) (5040990314553078035697854733869270961684569086370557617948052361049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5040990314553078035697854733869270961684569086370557617948052361049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5040990314553078035697854733869270961684569086370557617948052361049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75060429865046513149311450704176086613450871487267983265625 : Int) * 5040990314553078035697854733869270961684569086370557617948052361049 = (75060429865046513149311450704176086613450871487267983265625 : Int) * 5040990314553078035697854733869270961684569086370557617948052361049 := rfl
  have hBridge19 : (q11EdgeS001G028082P02LogP2 * (q11EdgeS001G028082P02LogY ^ 2)) = q11EdgeS001G028082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P02LogY ^ 2) 2 q11EdgeS001G028082P02LogP2 q11EdgeS001G028082P02LogP3 q11EdgeS001G028082P02LogP2_exact hBridge19
theorem q11EdgeS001G028082P02LogP4_exact : (q11EdgeS001G028082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G028082P02LogP4 := by
  have hBridge1 : q11EdgeS001G028082P02LogP4 = N3.frac (3166270852575281128667865318182016414444671124598563585506289800985675375390625) (86434637979709152770543057374864474519654728043320292606270528365956062934603843866013601) := rfl
  have hBridge2 : q11EdgeS001G028082P02LogP3 = N3.frac (75060429865046513149311450704176086613450871487267983265625) (5040990314553078035697854733869270961684569086370557617948052361049) := rfl
  have hBridge3 : q11EdgeS001G028082P02LogY = N3.frac (-6494840765) (130944112707) := rfl
  have hInt4 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6494840765 : Int) * (-6494840765 : Int) * (17146360652623518867849 : Int) = (42182956562705785225 : Int) * 130944112707 * 130944112707 := rfl
  have hBridge8 : (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) = N3.frac (42182956562705785225) (17146360652623518867849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P02LogY ^ 2) = (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) := pow_two q11EdgeS001G028082P02LogY
  have hBridge10 : (q11EdgeS001G028082P02LogY ^ 2) = N3.frac (42182956562705785225) (17146360652623518867849) := hBridge9.trans hBridge8
  have hInt11 : (5040990314553078035697854733869270961684569086370557617948052361049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86434637979709152770543057374864474519654728043320292606270528365956062934603843866013601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75060429865046513149311450704176086613450871487267983265625 : Int) * (42182956562705785225 : Int) * (86434637979709152770543057374864474519654728043320292606270528365956062934603843866013601 : Int) = (3166270852575281128667865318182016414444671124598563585506289800985675375390625 : Int) * 5040990314553078035697854733869270961684569086370557617948052361049 * 17146360652623518867849 := rfl
  have hBridge15 : (q11EdgeS001G028082P02LogP3 * (q11EdgeS001G028082P02LogY ^ 2)) = N3.frac (3166270852575281128667865318182016414444671124598563585506289800985675375390625) (86434637979709152770543057374864474519654728043320292606270528365956062934603843866013601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86434637979709152770543057374864474519654728043320292606270528365956062934603843866013601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (86434637979709152770543057374864474519654728043320292606270528365956062934603843866013601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3166270852575281128667865318182016414444671124598563585506289800985675375390625 : Int) * 86434637979709152770543057374864474519654728043320292606270528365956062934603843866013601 = (3166270852575281128667865318182016414444671124598563585506289800985675375390625 : Int) * 86434637979709152770543057374864474519654728043320292606270528365956062934603843866013601 := rfl
  have hBridge19 : (q11EdgeS001G028082P02LogP3 * (q11EdgeS001G028082P02LogY ^ 2)) = q11EdgeS001G028082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P02LogY ^ 2) 3 q11EdgeS001G028082P02LogP3 q11EdgeS001G028082P02LogP4 q11EdgeS001G028082P02LogP3_exact hBridge19
theorem q11EdgeS001G028082P02LogP5_exact : (q11EdgeS001G028082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G028082P02LogP5 := by
  have hBridge1 : q11EdgeS001G028082P02LogP5 = N3.frac (133562665839944496871630682262973410493953342447339422874732595687635732630439658273628281728515625) (1482039475679043419085142691213946628547746976690053440705234575914028099227682961987628749535888215744355614249) := rfl
  have hBridge2 : q11EdgeS001G028082P02LogP4 = N3.frac (3166270852575281128667865318182016414444671124598563585506289800985675375390625) (86434637979709152770543057374864474519654728043320292606270528365956062934603843866013601) := rfl
  have hBridge3 : q11EdgeS001G028082P02LogY = N3.frac (-6494840765) (130944112707) := rfl
  have hInt4 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6494840765 : Int) * (-6494840765 : Int) * (17146360652623518867849 : Int) = (42182956562705785225 : Int) * 130944112707 * 130944112707 := rfl
  have hBridge8 : (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) = N3.frac (42182956562705785225) (17146360652623518867849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P02LogY ^ 2) = (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) := pow_two q11EdgeS001G028082P02LogY
  have hBridge10 : (q11EdgeS001G028082P02LogY ^ 2) = N3.frac (42182956562705785225) (17146360652623518867849) := hBridge9.trans hBridge8
  have hInt11 : (86434637979709152770543057374864474519654728043320292606270528365956062934603843866013601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1482039475679043419085142691213946628547746976690053440705234575914028099227682961987628749535888215744355614249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3166270852575281128667865318182016414444671124598563585506289800985675375390625 : Int) * (42182956562705785225 : Int) * (1482039475679043419085142691213946628547746976690053440705234575914028099227682961987628749535888215744355614249 : Int) = (133562665839944496871630682262973410493953342447339422874732595687635732630439658273628281728515625 : Int) * 86434637979709152770543057374864474519654728043320292606270528365956062934603843866013601 * 17146360652623518867849 := rfl
  have hBridge15 : (q11EdgeS001G028082P02LogP4 * (q11EdgeS001G028082P02LogY ^ 2)) = N3.frac (133562665839944496871630682262973410493953342447339422874732595687635732630439658273628281728515625) (1482039475679043419085142691213946628547746976690053440705234575914028099227682961987628749535888215744355614249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1482039475679043419085142691213946628547746976690053440705234575914028099227682961987628749535888215744355614249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1482039475679043419085142691213946628547746976690053440705234575914028099227682961987628749535888215744355614249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133562665839944496871630682262973410493953342447339422874732595687635732630439658273628281728515625 : Int) * 1482039475679043419085142691213946628547746976690053440705234575914028099227682961987628749535888215744355614249 = (133562665839944496871630682262973410493953342447339422874732595687635732630439658273628281728515625 : Int) * 1482039475679043419085142691213946628547746976690053440705234575914028099227682961987628749535888215744355614249 := rfl
  have hBridge19 : (q11EdgeS001G028082P02LogP4 * (q11EdgeS001G028082P02LogY ^ 2)) = q11EdgeS001G028082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P02LogY ^ 2) 4 q11EdgeS001G028082P02LogP4 q11EdgeS001G028082P02LogP5 q11EdgeS001G028082P02LogP4_exact hBridge19
theorem q11EdgeS001G028082P02LogP6_exact : (q11EdgeS001G028082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G028082P02LogP6 := by
  have hBridge1 : q11EdgeS001G028082P02LogP6 = N3.frac (5634068131525566512188387000717486893025305005805321868533691756482059921891114119191200414352248734499405039306640625) (25411583351417940637983959201599482795521485665641495253430943977610033250321779173343107613564150144964246599729885399756583452380401) := rfl
  have hBridge2 : q11EdgeS001G028082P02LogP5 = N3.frac (133562665839944496871630682262973410493953342447339422874732595687635732630439658273628281728515625) (1482039475679043419085142691213946628547746976690053440705234575914028099227682961987628749535888215744355614249) := rfl
  have hBridge3 : q11EdgeS001G028082P02LogY = N3.frac (-6494840765) (130944112707) := rfl
  have hInt4 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6494840765 : Int) * (-6494840765 : Int) * (17146360652623518867849 : Int) = (42182956562705785225 : Int) * 130944112707 * 130944112707 := rfl
  have hBridge8 : (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) = N3.frac (42182956562705785225) (17146360652623518867849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P02LogY ^ 2) = (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) := pow_two q11EdgeS001G028082P02LogY
  have hBridge10 : (q11EdgeS001G028082P02LogY ^ 2) = N3.frac (42182956562705785225) (17146360652623518867849) := hBridge9.trans hBridge8
  have hInt11 : (1482039475679043419085142691213946628547746976690053440705234575914028099227682961987628749535888215744355614249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25411583351417940637983959201599482795521485665641495253430943977610033250321779173343107613564150144964246599729885399756583452380401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133562665839944496871630682262973410493953342447339422874732595687635732630439658273628281728515625 : Int) * (42182956562705785225 : Int) * (25411583351417940637983959201599482795521485665641495253430943977610033250321779173343107613564150144964246599729885399756583452380401 : Int) = (5634068131525566512188387000717486893025305005805321868533691756482059921891114119191200414352248734499405039306640625 : Int) * 1482039475679043419085142691213946628547746976690053440705234575914028099227682961987628749535888215744355614249 * 17146360652623518867849 := rfl
  have hBridge15 : (q11EdgeS001G028082P02LogP5 * (q11EdgeS001G028082P02LogY ^ 2)) = N3.frac (5634068131525566512188387000717486893025305005805321868533691756482059921891114119191200414352248734499405039306640625) (25411583351417940637983959201599482795521485665641495253430943977610033250321779173343107613564150144964246599729885399756583452380401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25411583351417940637983959201599482795521485665641495253430943977610033250321779173343107613564150144964246599729885399756583452380401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25411583351417940637983959201599482795521485665641495253430943977610033250321779173343107613564150144964246599729885399756583452380401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5634068131525566512188387000717486893025305005805321868533691756482059921891114119191200414352248734499405039306640625 : Int) * 25411583351417940637983959201599482795521485665641495253430943977610033250321779173343107613564150144964246599729885399756583452380401 = (5634068131525566512188387000717486893025305005805321868533691756482059921891114119191200414352248734499405039306640625 : Int) * 25411583351417940637983959201599482795521485665641495253430943977610033250321779173343107613564150144964246599729885399756583452380401 := rfl
  have hBridge19 : (q11EdgeS001G028082P02LogP5 * (q11EdgeS001G028082P02LogY ^ 2)) = q11EdgeS001G028082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P02LogY ^ 2) 5 q11EdgeS001G028082P02LogP5 q11EdgeS001G028082P02LogP6 q11EdgeS001G028082P02LogP5_exact hBridge19
def q11EdgeS001G028082P02LogPositive : QI := ⟨((1415085424281 : Rat) / 1099511627776), ((1415085424283 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G028082P02LogPositive_exact : logPos q11EdgeS001G028082P02LogArgument q11EdgeS001G028082P02LogK = q11EdgeS001G028082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G028082P02LogArgument q11EdgeS001G028082P02LogK q11EdgeS001G028082P02LogDown q11EdgeS001G028082P02LogUp q11EdgeS001G028082P02LogY q11EdgeS001G028082P02LogH0 q11EdgeS001G028082P02LogP6 q11EdgeS001G028082P02LogPositive
    q11EdgeS001G028082P02LogDown_exact q11EdgeS001G028082P02LogUp_exact q11EdgeS001G028082P02LogY_exact q11EdgeS001G028082P02LogH0_exact q11EdgeS001G028082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P02LogDown = N3.frac (62224635971) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G028082P02LogUp = N3.frac (995594175537) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G028082P02LogY = N3.frac (-6494840765) (130944112707) := rfl
  have hBridge7 : q11EdgeS001G028082P02LogH0 = N3.frac (5438607639740772063525142212331472266129858277725209012237998808103510549408821924718159977204693177861541490188) (5434144744156492536645523201117804304675072247863529282585860111684769697168170860621305414964923457729303918913) := rfl
  have hBridge8 : q11EdgeS001G028082P02LogP6 = N3.frac (5634068131525566512188387000717486893025305005805321868533691756482059921891114119191200414352248734499405039306640625) (25411583351417940637983959201599482795521485665641495253430943977610033250321779173343107613564150144964246599729885399756583452380401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (62224635971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62224635970 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G028082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (130944112707 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130944112706 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-6494840765 : Int) * 1 < (0 : Int) * 130944112707 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6494840764 rfl
  have hBridge16 : q11EdgeS001G028082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G028082P02LogY) = N3.frac (6494840765) (130944112707) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-6494840765) (130944112707))
  have hInt18 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5434144744156492536645523201117804304675072247863529282585860111684769697168170860621305414964923457729303918913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (711569261844979438364315717754153195255742427437609818333717718868986090881327223906229404302636341700534122654800660927491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-6494840765 : Int) * (5438607639740772063525142212331472266129858277725209012237998808103510549408821924718159977204693177861541490188 : Int) * (711569261844979438364315717754153195255742427437609818333717718868986090881327223906229404302636341700534122654800660927491 : Int) = (-35322890603428800430756263243072731766527132325842378960828738540892092655907963287285266555740512000892535196211869913820 : Int) * 130944112707 * 5434144744156492536645523201117804304675072247863529282585860111684769697168170860621305414964923457729303918913 := rfl
  have hBridge22 : (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogH0) = N3.frac (-35322890603428800430756263243072731766527132325842378960828738540892092655907963287285266555740512000892535196211869913820) (711569261844979438364315717754153195255742427437609818333717718868986090881327223906229404302636341700534122654800660927491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (711569261844979438364315717754153195255742427437609818333717718868986090881327223906229404302636341700534122654800660927491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (711569261844979438364315717754153195255742427437609818333717718868986090881327223906229404302636341700534122654800660927491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-35322890603428800430756263243072731766527132325842378960828738540892092655907963287285266555740512000892535196211869913820 : Int) * (711569261844979438364315717754153195255742427437609818333717718868986090881327223906229404302636341700534122654800660927491 : Int) = (-70645781206857600861512526486145463533054264651684757921657477081784185311815926574570533111481024001785070392423739827640 : Int) * 1 * 711569261844979438364315717754153195255742427437609818333717718868986090881327223906229404302636341700534122654800660927491 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogH0)) = N3.frac (-70645781206857600861512526486145463533054264651684757921657477081784185311815926574570533111481024001785070392423739827640) (711569261844979438364315717754153195255742427437609818333717718868986090881327223906229404302636341700534122654800660927491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (25411583351417940637983959201599482795521485665641495253430943977610033250321779173343107613564150144964246599729885399756583452380401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3327497234431395607162007038952332409849672853841844871921267056645571078424152596091005173332173878556868695240371629541919813953750395981855507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6494840765 : Int) * (5634068131525566512188387000717486893025305005805321868533691756482059921891114119191200414352248734499405039306640625 : Int) * (3327497234431395607162007038952332409849672853841844871921267056645571078424152596091005173332173878556868695240371629541919813953750395981855507 : Int) = (36592375373419631023080005251856018121173945128262966125698591995944135771871123872590077280419876150246397717535196866455078125 : Int) * 130944112707 * 25411583351417940637983959201599482795521485665641495253430943977610033250321779173343107613564150144964246599729885399756583452380401 := rfl
  have hBridge32 : ((-q11EdgeS001G028082P02LogY) * q11EdgeS001G028082P02LogP6) = N3.frac (36592375373419631023080005251856018121173945128262966125698591995944135771871123872590077280419876150246397717535196866455078125) (3327497234431395607162007038952332409849672853841844871921267056645571078424152596091005173332173878556868695240371629541919813953750395981855507) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (130944112707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-6494840765 : Int) * (-6494840765 : Int) * (17146360652623518867849 : Int) = (42182956562705785225 : Int) * 130944112707 * 130944112707 := rfl
  have hBridge37 : (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) = N3.frac (42182956562705785225) (17146360652623518867849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G028082P02LogY ^ 2) = (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogY) := pow_two q11EdgeS001G028082P02LogY
  have hBridge39 : (q11EdgeS001G028082P02LogY ^ 2) = N3.frac (42182956562705785225) (17146360652623518867849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 17146360652623518867849 - (42182956562705785225 : Int) * 1) * (17146360652623518867849 : Int) = (17104177696060813082624 : Int) * 1 * 17146360652623518867849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G028082P02LogY ^ 2)) = N3.frac (17104177696060813082624) (17146360652623518867849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3327497234431395607162007038952332409849672853841844871921267056645571078424152596091005173332173878556868695240371629541919813953750395981855507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (17146360652623518867849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3319311026632187410789858103775722329313838497804046915093930595179903340207990511179199972176011552683308630076735304607633084981082541451640832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (17104177696060813082624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (36592375373419631023080005251856018121173945128262966125698591995944135771871123872590077280419876150246397717535196866455078125 : Int) * 17146360652623518867849 * (3319311026632187410789858103775722329313838497804046915093930595179903340207990511179199972176011552683308630076735304607633084981082541451640832 : Int) = (36592375373419631023080005251856018121173945128262966125698591995944135771871123872590077280419876150246397717535196866455078125 : Int) * 3327497234431395607162007038952332409849672853841844871921267056645571078424152596091005173332173878556868695240371629541919813953750395981855507 * (17104177696060813082624 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G028082P02LogY) * q11EdgeS001G028082P02LogP6) / ((1 : Rat) - (q11EdgeS001G028082P02LogY ^ 2))) = N3.frac (36592375373419631023080005251856018121173945128262966125698591995944135771871123872590077280419876150246397717535196866455078125) (3319311026632187410789858103775722329313838497804046915093930595179903340207990511179199972176011552683308630076735304607633084981082541451640832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3319311026632187410789858103775722329313838497804046915093930595179903340207990511179199972176011552683308630076735304607633084981082541451640832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1659655513316093705394929051887861164656919248902023457546965297589951670103995255589599986088005776341654315038367652303816542490541270725820416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (36592375373419631023080005251856018121173945128262966125698591995944135771871123872590077280419876150246397717535196866455078125 : Int) * (1659655513316093705394929051887861164656919248902023457546965297589951670103995255589599986088005776341654315038367652303816542490541270725820416 : Int) = (36592375373419631023080005251856018121173945128262966125698591995944135771871123872590077280419876150246397717535196866455078125 : Int) * 1 * 3319311026632187410789858103775722329313838497804046915093930595179903340207990511179199972176011552683308630076735304607633084981082541451640832 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G028082P02LogY) * q11EdgeS001G028082P02LogP6) / ((1 : Rat) - (q11EdgeS001G028082P02LogY ^ 2)))) = N3.frac (36592375373419631023080005251856018121173945128262966125698591995944135771871123872590077280419876150246397717535196866455078125) (1659655513316093705394929051887861164656919248902023457546965297589951670103995255589599986088005776341654315038367652303816542490541270725820416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G028082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G028082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G028082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G028082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((995594175537 : Int) * 68719476736 - (62224635971 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS001G028082P02LogUp - q11EdgeS001G028082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (995594175536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (62224635971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (995594175536 : Int) = (1 : Int) * 1099511627776 * (62224635971 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G028082P02LogUp - q11EdgeS001G028082P02LogDown) / q11EdgeS001G028082P02LogDown) = N3.frac (1) (995594175536) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (711569261844979438364315717754153195255742427437609818333717718868986090881327223906229404302636341700534122654800660927491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1659655513316093705394929051887861164656919248902023457546965297589951670103995255589599986088005776341654315038367652303816542490541270725820416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (18256210646477030759344219570766472811226111737922258033016618273489468371143947811485599846968063539758197465422044175341981967395953977984024576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-70645781206857600861512526486145463533054264651684757921657477081784185311815926574570533111481024001785070392423739827640 : Int) * 1659655513316093705394929051887861164656919248902023457546965297589951670103995255589599986088005776341654315038367652303816542490541270725820416 - (36592375373419631023080005251856018121173945128262966125698591995944135771871123872590077280419876150246397717535196866455078125 : Int) * 711569261844979438364315717754153195255742427437609818333717718868986090881327223906229404302636341700534122654800660927491) * (18256210646477030759344219570766472811226111737922258033016618273489468371143947811485599846968063539758197465422044175341981967395953977984024576 : Int) = (-1812506992858689292465813004714239351722749367433418412740563814819890520137554012347063964138085129569845717379906823835511532853961557264250415 : Int) * 711569261844979438364315717754153195255742427437609818333717718868986090881327223906229404302636341700534122654800660927491 * 1659655513316093705394929051887861164656919248902023457546965297589951670103995255589599986088005776341654315038367652303816542490541270725820416 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082P02LogY) * q11EdgeS001G028082P02LogP6) / ((1 : Rat) - (q11EdgeS001G028082P02LogY ^ 2))))) = N3.frac (-1812506992858689292465813004714239351722749367433418412740563814819890520137554012347063964138085129569845717379906823835511532853961557264250415) (18256210646477030759344219570766472811226111737922258033016618273489468371143947811485599846968063539758197465422044175341981967395953977984024576) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G028082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (18256210646477030759344219570766472811226111737922258033016618273489468371143947811485599846968063539758197465422044175341981967395953977984024576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8705239604223742847129926476844059377301269406281594292171773087258085427829717546217727588161498803977106793128034675284377082536675442688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1812506992858689292465813004714239351722749367433418412740563814819890520137554012347063964138085129569845717379906823835511532853961557264250415 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 18256210646477030759344219570766472811226111737922258033016618273489468371143947811485599846968063539758197465422044175341981967395953977984024576) * (8705239604223742847129926476844059377301269406281594292171773087258085427829717546217727588161498803977106793128034675284377082536675442688000000000000000000000 : Int) = (11203753891834893873790081531472107776021858745499349571884373024925758955136185158534923566832071705445928368032173327630897764338384017124982231484653784838917 : Int) * 18256210646477030759344219570766472811226111737922258033016618273489468371143947811485599846968063539758197465422044175341981967395953977984024576 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082P02LogY) * q11EdgeS001G028082P02LogP6) / ((1 : Rat) - (q11EdgeS001G028082P02LogY ^ 2))))) + ((q11EdgeS001G028082P02LogK : Rat) * L2.lo)) = N3.frac (11203753891834893873790081531472107776021858745499349571884373024925758955136185158534923566832071705445928368032173327630897764338384017124982231484653784838917) (8705239604223742847129926476844059377301269406281594292171773087258085427829717546217727588161498803977106793128034675284377082536675442688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (711569261844979438364315717754153195255742427437609818333717718868986090881327223906229404302636341700534122654800660927491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1659655513316093705394929051887861164656919248902023457546965297589951670103995255589599986088005776341654315038367652303816542490541270725820416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (18256210646477030759344219570766472811226111737922258033016618273489468371143947811485599846968063539758197465422044175341981967395953977984024576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-70645781206857600861512526486145463533054264651684757921657477081784185311815926574570533111481024001785070392423739827640 : Int) * 1659655513316093705394929051887861164656919248902023457546965297589951670103995255589599986088005776341654315038367652303816542490541270725820416 + (36592375373419631023080005251856018121173945128262966125698591995944135771871123872590077280419876150246397717535196866455078125 : Int) * 711569261844979438364315717754153195255742427437609818333717718868986090881327223906229404302636341700534122654800660927491) * (18256210646477030759344219570766472811226111737922258033016618273489468371143947811485599846968063539758197465422044175341981967395953977984024576 : Int) = (-1812506992858688487433554789482356843962633826601019746913770993034635754768530101576076982973359932588145548142631518414761747079630495252531665 : Int) * 711569261844979438364315717754153195255742427437609818333717718868986090881327223906229404302636341700534122654800660927491 * 1659655513316093705394929051887861164656919248902023457546965297589951670103995255589599986088005776341654315038367652303816542490541270725820416 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P02LogY) * q11EdgeS001G028082P02LogP6) / ((1 : Rat) - (q11EdgeS001G028082P02LogY ^ 2))))) = N3.frac (-1812506992858688487433554789482356843962633826601019746913770993034635754768530101576076982973359932588145548142631518414761747079630495252531665) (18256210646477030759344219570766472811226111737922258033016618273489468371143947811485599846968063539758197465422044175341981967395953977984024576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (18256210646477030759344219570766472811226111737922258033016618273489468371143947811485599846968063539758197465422044175341981967395953977984024576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (995594175536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (18256210646477030759344219570766472811226111737922258033016618273489468371143947811485599846968063539758197465422044175341981967395953977984024576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1812506992858688487433554789482356843962633826601019746913770993034635754768530101576076982973359932588145548142631518414761747079630495252531665 : Int) * 995594175536 + (1 : Int) * 18256210646477030759344219570766472811226111737922258033016618273489468371143947811485599846968063539758197465422044175341981967395953977984024576) * (18256210646477030759344219570766472811226111737922258033016618273489468371143947811485599846968063539758197465422044175341981967395953977984024576 : Int) = (-1812506992840351487182776505624953741515596699350235850421505869533724841868701997361991877510849584615225239497522267919555217863133942018525649 : Int) * 18256210646477030759344219570766472811226111737922258033016618273489468371143947811485599846968063539758197465422044175341981967395953977984024576 * 995594175536 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P02LogY) * q11EdgeS001G028082P02LogP6) / ((1 : Rat) - (q11EdgeS001G028082P02LogY ^ 2))))) + ((q11EdgeS001G028082P02LogUp - q11EdgeS001G028082P02LogDown) / q11EdgeS001G028082P02LogDown)) = N3.frac (-1812506992840351487182776505624953741515596699350235850421505869533724841868701997361991877510849584615225239497522267919555217863133942018525649) (18256210646477030759344219570766472811226111737922258033016618273489468371143947811485599846968063539758197465422044175341981967395953977984024576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G028082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (18256210646477030759344219570766472811226111737922258033016618273489468371143947811485599846968063539758197465422044175341981967395953977984024576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8705239604223742847129926476844059377301269406281594292171773087258085427829717546217727588161498803977106793128034675284377082536675442688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1812506992840351487182776505624953741515596699350235850421505869533724841868701997361991877510849584615225239497522267919555217863133942018525649 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 18256210646477030759344219570766472811226111737922258033016618273489468371143947811485599846968063539758197465422044175341981967395953977984024576) * (8705239604223742847129926476844059377301269406281594292171773087258085427829717546217727588161498803977106793128034675284377082536675442688000000000000000000000 : Int) = (11203753891843638020766337387214676589215104207547267656954749501576955527599642862855855489444034710787263510919441719714768036937447749079751714066170006818043 : Int) * 18256210646477030759344219570766472811226111737922258033016618273489468371143947811485599846968063539758197465422044175341981967395953977984024576 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P02LogY) * q11EdgeS001G028082P02LogP6) / ((1 : Rat) - (q11EdgeS001G028082P02LogY ^ 2))))) + ((q11EdgeS001G028082P02LogUp - q11EdgeS001G028082P02LogDown) / q11EdgeS001G028082P02LogDown)) + ((q11EdgeS001G028082P02LogK : Rat) * L2.hi)) = N3.frac (11203753891843638020766337387214676589215104207547267656954749501576955527599642862855855489444034710787263510919441719714768036937447749079751714066170006818043) (8705239604223742847129926476844059377301269406281594292171773087258085427829717546217727588161498803977106793128034675284377082536675442688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8705239604223742847129926476844059377301269406281594292171773087258085427829717546217727588161498803977106793128034675284377082536675442688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1415085424281 : Int) * 8705239604223742847129926476844059377301269406281594292171773087258085427829717546217727588161498803977106793128034675284377082536675442688000000000000000000000 ≤ (11203753891834893873790081531472107776021858745499349571884373024925758955136185158534923566832071705445928368032173327630897764338384017124982231484653784838917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2359532122451915575440908552777652473256336232834312178641197725836640509763159414081716722386887322117853771946150407731529787129093867440520132036900622958592 rfl
  have hInt115 : (11203753891834893873790081531472107776021858745499349571884373024925758955136185158534923566832071705445928368032173327630897764338384017124982231484653784838917 : Int) * 1099511627776 < ((1415085424281 : Int)+1) * 8705239604223742847129926476844059377301269406281594292171773087258085427829717546217727588161498803977106793128034675284377082536675442688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6345707481771827271689017924066406904044933173447282113530575361421444918066558132136010865774611481859253021181884267552847295407581575247479867963099377041407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082P02LogY) * q11EdgeS001G028082P02LogP6) / ((1 : Rat) - (q11EdgeS001G028082P02LogY ^ 2))))) + ((q11EdgeS001G028082P02LogK : Rat) * L2.lo))) = N3.frac (1415085424281) 1099511627776 := root129_rdn_cert (1415085424281 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8705239604223742847129926476844059377301269406281594292171773087258085427829717546217727588161498803977106793128034675284377082536675442688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1415085424283 : Int)-1) * 8705239604223742847129926476844059377301269406281594292171773087258085427829717546217727588161498803977106793128034675284377082536675442688000000000000000000000 < (11203753891843638020766337387214676589215104207547267656954749501576955527599642862855855489444034710787263510919441719714768036937447749079751714066170006818043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3268583793603837097674655085731375520586711054191201246366225406026873837169408808224694747769773971274765225148511871860566839746358624804699970455477176762367 rfl
  have hInt119 : (11203753891843638020766337387214676589215104207547267656954749501576955527599642862855855489444034710787263510919441719714768036937447749079751714066170006818043 : Int) * 1099511627776 ≤ (1415085424283 : Int) * 8705239604223742847129926476844059377301269406281594292171773087258085427829717546217727588161498803977106793128034675284377082536675442688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5436655810619905749455271391112683856714558352090393045805547681231211590660308737993032840391724832702341567979522803423810242790316817883300029544522823237632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P02LogY) * q11EdgeS001G028082P02LogP6) / ((1 : Rat) - (q11EdgeS001G028082P02LogY ^ 2))))) + ((q11EdgeS001G028082P02LogUp - q11EdgeS001G028082P02LogDown) / q11EdgeS001G028082P02LogDown)) + ((q11EdgeS001G028082P02LogK : Rat) * L2.hi))) = N3.frac (1415085424283) 1099511627776 := root129_rup_cert (1415085424283 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G028082P02LogPositive.lo = N3.frac (1415085424281) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G028082P02LogPositive.hi = N3.frac (1415085424283) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1415085424281 : Int) * 1099511627776 = (1415085424281 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082P02LogY) * q11EdgeS001G028082P02LogP6) / ((1 : Rat) - (q11EdgeS001G028082P02LogY ^ 2))))) + ((q11EdgeS001G028082P02LogK : Rat) * L2.lo))) = q11EdgeS001G028082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1415085424283 : Int) * 1099511627776 = (1415085424283 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G028082P02LogY * q11EdgeS001G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P02LogY) * q11EdgeS001G028082P02LogP6) / ((1 : Rat) - (q11EdgeS001G028082P02LogY ^ 2))))) + ((q11EdgeS001G028082P02LogUp - q11EdgeS001G028082P02LogDown) / q11EdgeS001G028082P02LogDown)) + ((q11EdgeS001G028082P02LogK : Rat) * L2.hi))) = q11EdgeS001G028082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G028082P02LogValue : QI := ⟨((1415085424281 : Rat) / 1099511627776), ((1415085424283 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G028082P02LogValue_exact : logI q11EdgeS001G028082P02LogArgument = q11EdgeS001G028082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G028082P02LogArgument q11EdgeS001G028082P02LogK q11EdgeS001G028082P02LogPositive q11EdgeS001G028082P02LogValue q11EdgeS001G028082P02LogK_exact q11EdgeS001G028082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P02LogArgument = N3.frac (91050265516877920050851997708529298374609561) (25138462063112790426880581496135014025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25138462063112790426880581496135014025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25138462063112790426880581496135014024999999 rfl
  have hInt7 : (0 : Int) * 25138462063112790426880581496135014025000000 < (91050265516877920050851997708529298374609561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91050265516877920050851997708529298374609560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G028082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082P02LogPositive.lo = N3.frac (1415085424281) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G028082P02LogPositive.hi = N3.frac (1415085424283) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G028082P02LogValue.lo = N3.frac (1415085424281) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G028082P02LogValue.hi = N3.frac (1415085424283) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1415085424281 : Int) * 1099511627776 = (1415085424281 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G028082P02LogPositive.lo = q11EdgeS001G028082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1415085424283 : Int) * 1099511627776 = (1415085424283 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G028082P02LogPositive.hi = q11EdgeS001G028082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G028082P02AtanMagnitude : Rat := ((9523009627722798656581 : Rat) / 602123863650000000000)
def q11EdgeS001G028082P02AtanReduced : Rat := ((602123863650000000000 : Rat) / 9523009627722798656581)
def q11EdgeS001G028082P02AtanRatio : Rat := ((602123863650000000000 : Rat) / 9523009627722798656581)
def q11EdgeS001G028082P02AtanDown : Rat := ((69520268835 : Rat) / 1099511627776)
def q11EdgeS001G028082P02AtanUp : Rat := ((17380067209 : Rat) / 274877906944)
def q11EdgeS001G028082P02AtanIndex : Nat := 0
theorem q11EdgeS001G028082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G028082P02AtanArgument = q11EdgeS001G028082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G028082P02AtanArgument = N3.frac (9523009627722798656581) (602123863650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt5 : (0 : Int) * 602123863650000000000 ≤ (9523009627722798656581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9523009627722798656581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G028082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G028082P02AtanMagnitude = N3.frac (9523009627722798656581) (602123863650000000000) := rfl
  have hInt8 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9523009627722798656581 : Int) * 602123863650000000000 = (9523009627722798656581 : Int) * 602123863650000000000 := rfl
  have hBridge11 : q11EdgeS001G028082P02AtanArgument = q11EdgeS001G028082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G028082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G028082P02AtanMagnitude = q11EdgeS001G028082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G028082P02AtanMagnitude = N3.frac (9523009627722798656581) (602123863650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt5 : (1 : Int) * 602123863650000000000 < (9523009627722798656581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8920885764072798656580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G028082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9523009627722798656581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9523009627722798656581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 602123863650000000000 * (9523009627722798656581 : Int) = (602123863650000000000 : Int) * 1 * (9523009627722798656581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G028082P02AtanMagnitude) = N3.frac (602123863650000000000) (9523009627722798656581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G028082P02AtanReduced = N3.frac (602123863650000000000) (9523009627722798656581) := rfl
  have hInt14 : (9523009627722798656581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9523009627722798656581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (602123863650000000000 : Int) * 9523009627722798656581 = (602123863650000000000 : Int) * 9523009627722798656581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G028082P02AtanMagnitude) = q11EdgeS001G028082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G028082P02AtanIndex_exact : atIdx q11EdgeS001G028082P02AtanReduced = q11EdgeS001G028082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G028082P02AtanReduced = N3.frac (602123863650000000000) (9523009627722798656581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9523009627722798656581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9523009627722798656580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (602123863650000000000 : Int) * 8 < (1 : Int) * 9523009627722798656581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4706018718522798656580 rfl
  have hBridge13 : q11EdgeS001G028082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G028082P02AtanIndex]
theorem q11EdgeS001G028082P02AtanRatio_exact : (q11EdgeS001G028082P02AtanReduced - (q11EdgeS001G028082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G028082P02AtanReduced * ((q11EdgeS001G028082P02AtanIndex : Rat) / 4)) = q11EdgeS001G028082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G028082P02AtanReduced = N3.frac (602123863650000000000) (9523009627722798656581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G028082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G028082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G028082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G028082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9523009627722798656581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9523009627722798656581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((602123863650000000000 : Int) * 1 - (0 : Int) * 9523009627722798656581) * (9523009627722798656581 : Int) = (602123863650000000000 : Int) * 9523009627722798656581 * 1 := rfl
  have hBridge16 : (q11EdgeS001G028082P02AtanReduced - ((q11EdgeS001G028082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (602123863650000000000) (9523009627722798656581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9523009627722798656581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (602123863650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9523009627722798656581 * 1 := rfl
  have hBridge22 : (q11EdgeS001G028082P02AtanReduced * ((q11EdgeS001G028082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G028082P02AtanReduced * ((q11EdgeS001G028082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9523009627722798656581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9523009627722798656581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (602123863650000000000 : Int) * 1 * (9523009627722798656581 : Int) = (602123863650000000000 : Int) * 9523009627722798656581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082P02AtanReduced - ((q11EdgeS001G028082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082P02AtanReduced * ((q11EdgeS001G028082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (602123863650000000000) (9523009627722798656581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G028082P02AtanRatio = N3.frac (602123863650000000000) (9523009627722798656581) := rfl
  have hInt35 : (9523009627722798656581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9523009627722798656581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (602123863650000000000 : Int) * 9523009627722798656581 = (602123863650000000000 : Int) * 9523009627722798656581 := rfl
  have hBridge38 : ((q11EdgeS001G028082P02AtanReduced - ((q11EdgeS001G028082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082P02AtanReduced * ((q11EdgeS001G028082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G028082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G028082P02AtanDown_exact : rdn q11EdgeS001G028082P02AtanRatio = q11EdgeS001G028082P02AtanDown := by
  have hBridge1 : q11EdgeS001G028082P02AtanRatio = N3.frac (602123863650000000000) (9523009627722798656581) := rfl
  have hInt2 : 0 < (9523009627722798656581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (69520268835 : Int) * 9523009627722798656581 ≤ (602123863650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7003545278312038046865 rfl
  have hInt4 : (602123863650000000000 : Int) * 1099511627776 < ((69520268835 : Int)+1) * 9523009627722798656581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2519464349410760609715 rfl
  have hBridge5 : (rdn q11EdgeS001G028082P02AtanRatio) = N3.frac (69520268835) 1099511627776 := root129_rdn_cert (69520268835 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082P02AtanDown = N3.frac (69520268835) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69520268835 : Int) * 1099511627776 = (69520268835 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G028082P02AtanRatio) = q11EdgeS001G028082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G028082P02AtanUp_exact : rup q11EdgeS001G028082P02AtanRatio = q11EdgeS001G028082P02AtanUp := by
  have hBridge1 : q11EdgeS001G028082P02AtanRatio = N3.frac (602123863650000000000) (9523009627722798656581) := rfl
  have hInt2 : 0 < (9523009627722798656581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((69520268836 : Int)-1) * 9523009627722798656581 < (602123863650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7003545278312038046864 rfl
  have hInt4 : (602123863650000000000 : Int) * 1099511627776 ≤ (69520268836 : Int) * 9523009627722798656581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2519464349410760609716 rfl
  have hBridge5 : (rup q11EdgeS001G028082P02AtanRatio) = N3.frac (69520268836) 1099511627776 := root129_rup_cert (69520268836 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082P02AtanUp = N3.frac (17380067209) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69520268836 : Int) * 274877906944 = (17380067209 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G028082P02AtanRatio) = q11EdgeS001G028082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G028082P02AtanH0 : Rat := ((198568907876669186127516921517033816569656251113358092291201762194414887259396424605578523209050648029231268049387628390177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS001G028082P02AtanH1 : Rat := ((164077609573756416930477461142796473933547025044264005111613510393720608057415289628493470332469557 : Rat) / (231 * 2 ^ 320))
def q11EdgeS001G028082P02AtanH2 : Rat := ((135659933521545539840083322323811195930872751719274520867913730288885737877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G028082P02AtanH3 : Rat := ((16026692945694538278482902733431400461221961392311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G028082P02AtanH4 : Rat := ((13254686405750904871452911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G028082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082P02AtanP1 : Rat := ((4833067778890672257225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G028082P02AtanP2 : Rat := ((23358544155351216059098647461890276564700625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G028082P02AtanP3 : Rat := ((112893427119022995856682315441449439970189452697122674425118265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G028082P02AtanP4 : Rat := ((545621585057492455673925045198854194430043169409879567621857380124381396131795875390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G028082P02AtanP5 : Rat := ((2637026102208623073749579547631278888202712331560549785186261498099812095829644115973236366708362797353515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G028082P02AtanP6 : Rat := ((12744925886678156802301808423660305879587638871237543838466919658682046463780570841858490928158302271447815378210102268008056640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G028082P02AtanH6_exact : hsum (-q11EdgeS001G028082P02AtanDown ^ 2) 6 0 = q11EdgeS001G028082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G028082P02AtanDown = N3.frac (69520268835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69520268835 : Int) * (69520268835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4833067778890672257225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P02AtanDown ^ 2) = (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) := pow_two q11EdgeS001G028082P02AtanDown
  have hBridge8 : (q11EdgeS001G028082P02AtanDown ^ 2) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P02AtanDown ^ 2)) = N3.frac (-4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G028082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G028082P02AtanH5_exact : hsum (-q11EdgeS001G028082P02AtanDown ^ 2) 5 1 = q11EdgeS001G028082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G028082P02AtanDown = N3.frac (69520268835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69520268835 : Int) * (69520268835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4833067778890672257225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P02AtanDown ^ 2) = (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) := pow_two q11EdgeS001G028082P02AtanDown
  have hBridge8 : (q11EdgeS001G028082P02AtanDown ^ 2) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P02AtanDown ^ 2)) = N3.frac (-4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4833067778890672257225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P02AtanDown ^ 2)) * q11EdgeS001G028082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082P02AtanDown ^ 2)) * q11EdgeS001G028082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082P02AtanDown ^ 2)) * q11EdgeS001G028082P02AtanH6)) = q11EdgeS001G028082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P02AtanDown ^ 2) 5 0 q11EdgeS001G028082P02AtanH6 q11EdgeS001G028082P02AtanH5 q11EdgeS001G028082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f8d65192d8a6d3d7 : q11EdgeS001G028082P02AtanH4 = N3.frac (13254686405750904871452911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G028082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P02AtanH4_exact : hsum (-q11EdgeS001G028082P02AtanDown ^ 2) 4 2 = q11EdgeS001G028082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G028082P02AtanDown = N3.frac (69520268835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69520268835 : Int) * (69520268835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4833067778890672257225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P02AtanDown ^ 2) = (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) := pow_two q11EdgeS001G028082P02AtanDown
  have hBridge8 : (q11EdgeS001G028082P02AtanDown ^ 2) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P02AtanDown ^ 2)) = N3.frac (-4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P02AtanH4 = N3.frac (13254686405750904871452911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f8d65192d8a6d3d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4833067778890672257225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4833067778890672257225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P02AtanDown ^ 2)) * q11EdgeS001G028082P02AtanH5) = N3.frac (-4833067778890672257225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4833067778890672257225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13254686405750904871452911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082P02AtanDown ^ 2)) * q11EdgeS001G028082P02AtanH5)) = N3.frac (13254686405750904871452911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13254686405750904871452911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13254686405750904871452911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082P02AtanDown ^ 2)) * q11EdgeS001G028082P02AtanH5)) = q11EdgeS001G028082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P02AtanDown ^ 2) 4 1 q11EdgeS001G028082P02AtanH5 q11EdgeS001G028082P02AtanH4 q11EdgeS001G028082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0c8c7620baf41756 : q11EdgeS001G028082P02AtanH3 = N3.frac (16026692945694538278482902733431400461221961392311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G028082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P02AtanH3_exact : hsum (-q11EdgeS001G028082P02AtanDown ^ 2) 3 3 = q11EdgeS001G028082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G028082P02AtanDown = N3.frac (69520268835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69520268835 : Int) * (69520268835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4833067778890672257225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P02AtanDown ^ 2) = (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) := pow_two q11EdgeS001G028082P02AtanDown
  have hBridge8 : (q11EdgeS001G028082P02AtanDown ^ 2) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P02AtanDown ^ 2)) = N3.frac (-4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P02AtanH3 = N3.frac (16026692945694538278482902733431400461221961392311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0c8c7620baf41756
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P02AtanH4 = N3.frac (13254686405750904871452911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f8d65192d8a6d3d7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4833067778890672257225 : Int) * (13254686405750904871452911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-7117866420770545965375775206816107856185225775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P02AtanDown ^ 2)) * q11EdgeS001G028082P02AtanH4) = N3.frac (-7117866420770545965375775206816107856185225775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-7117866420770545965375775206816107856185225775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16026692945694538278482902733431400461221961392311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082P02AtanDown ^ 2)) * q11EdgeS001G028082P02AtanH4)) = N3.frac (16026692945694538278482902733431400461221961392311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16026692945694538278482902733431400461221961392311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16026692945694538278482902733431400461221961392311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082P02AtanDown ^ 2)) * q11EdgeS001G028082P02AtanH4)) = q11EdgeS001G028082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P02AtanDown ^ 2) 3 2 q11EdgeS001G028082P02AtanH4 q11EdgeS001G028082P02AtanH3 q11EdgeS001G028082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_38f7088623b5de79 : q11EdgeS001G028082P02AtanH2 = N3.frac (135659933521545539840083322323811195930872751719274520867913730288885737877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G028082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P02AtanH2_exact : hsum (-q11EdgeS001G028082P02AtanDown ^ 2) 2 4 = q11EdgeS001G028082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G028082P02AtanDown = N3.frac (69520268835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69520268835 : Int) * (69520268835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4833067778890672257225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P02AtanDown ^ 2) = (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) := pow_two q11EdgeS001G028082P02AtanDown
  have hBridge8 : (q11EdgeS001G028082P02AtanDown ^ 2) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P02AtanDown ^ 2)) = N3.frac (-4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P02AtanH2 = N3.frac (135659933521545539840083322323811195930872751719274520867913730288885737877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_38f7088623b5de79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P02AtanH3 = N3.frac (16026692945694538278482902733431400461221961392311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0c8c7620baf41756
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4833067778890672257225 : Int) * (16026692945694538278482902733431400461221961392311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-77458093278010707566117046678705957568701668029627781489989442129196975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P02AtanDown ^ 2)) * q11EdgeS001G028082P02AtanH3) = N3.frac (-77458093278010707566117046678705957568701668029627781489989442129196975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-77458093278010707566117046678705957568701668029627781489989442129196975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135659933521545539840083322323811195930872751719274520867913730288885737877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082P02AtanDown ^ 2)) * q11EdgeS001G028082P02AtanH3)) = N3.frac (135659933521545539840083322323811195930872751719274520867913730288885737877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135659933521545539840083322323811195930872751719274520867913730288885737877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135659933521545539840083322323811195930872751719274520867913730288885737877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082P02AtanDown ^ 2)) * q11EdgeS001G028082P02AtanH3)) = q11EdgeS001G028082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P02AtanDown ^ 2) 2 3 q11EdgeS001G028082P02AtanH3 q11EdgeS001G028082P02AtanH2 q11EdgeS001G028082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b1dbb8c7e274bd9a : q11EdgeS001G028082P02AtanH1 = N3.frac (164077609573756416930477461142796473933547025044264005111613510393720608057415289628493470332469557) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G028082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P02AtanH1_exact : hsum (-q11EdgeS001G028082P02AtanDown ^ 2) 1 5 = q11EdgeS001G028082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G028082P02AtanDown = N3.frac (69520268835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69520268835 : Int) * (69520268835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4833067778890672257225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P02AtanDown ^ 2) = (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) := pow_two q11EdgeS001G028082P02AtanDown
  have hBridge8 : (q11EdgeS001G028082P02AtanDown ^ 2) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P02AtanDown ^ 2)) = N3.frac (-4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P02AtanH1 = N3.frac (164077609573756416930477461142796473933547025044264005111613510393720608057415289628493470332469557) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b1dbb8c7e274bd9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P02AtanH2 = N3.frac (135659933521545539840083322323811195930872751719274520867913730288885737877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_38f7088623b5de79
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4833067778890672257225 : Int) * (135659933521545539840083322323811195930872751719274520867913730288885737877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-131130730717886471313070077419679630287074392399419391436231136196770275898010907758203453882265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P02AtanDown ^ 2)) * q11EdgeS001G028082P02AtanH2) = N3.frac (-131130730717886471313070077419679630287074392399419391436231136196770275898010907758203453882265) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-131130730717886471313070077419679630287074392399419391436231136196770275898010907758203453882265 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164077609573756416930477461142796473933547025044264005111613510393720608057415289628493470332469557 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082P02AtanDown ^ 2)) * q11EdgeS001G028082P02AtanH2)) = N3.frac (164077609573756416930477461142796473933547025044264005111613510393720608057415289628493470332469557) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164077609573756416930477461142796473933547025044264005111613510393720608057415289628493470332469557 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164077609573756416930477461142796473933547025044264005111613510393720608057415289628493470332469557 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082P02AtanDown ^ 2)) * q11EdgeS001G028082P02AtanH2)) = q11EdgeS001G028082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P02AtanDown ^ 2) 1 4 q11EdgeS001G028082P02AtanH2 q11EdgeS001G028082P02AtanH1 q11EdgeS001G028082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_57da1a867621cd9d : q11EdgeS001G028082P02AtanH0 = N3.frac (198568907876669186127516921517033816569656251113358092291201762194414887259396424605578523209050648029231268049387628390177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G028082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P02AtanH0_exact : hsum (-q11EdgeS001G028082P02AtanDown ^ 2) 0 6 = q11EdgeS001G028082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G028082P02AtanDown = N3.frac (69520268835) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69520268835 : Int) * (69520268835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4833067778890672257225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P02AtanDown ^ 2) = (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) := pow_two q11EdgeS001G028082P02AtanDown
  have hBridge8 : (q11EdgeS001G028082P02AtanDown ^ 2) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P02AtanDown ^ 2)) = N3.frac (-4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P02AtanH0 = N3.frac (198568907876669186127516921517033816569656251113358092291201762194414887259396424605578523209050648029231268049387628390177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_57da1a867621cd9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P02AtanH1 = N3.frac (164077609573756416930477461142796473933547025044264005111613510393720608057415289628493470332469557) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b1dbb8c7e274bd9a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4833067778890672257225 : Int) * (164077609573756416930477461142796473933547025044264005111613510393720608057415289628493470332469557 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-264332736022775275988854727198097753731094934492118196759008259214979635900347380904168993519964991333276192513928599775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P02AtanDown ^ 2)) * q11EdgeS001G028082P02AtanH1) = N3.frac (-264332736022775275988854727198097753731094934492118196759008259214979635900347380904168993519964991333276192513928599775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-264332736022775275988854727198097753731094934492118196759008259214979635900347380904168993519964991333276192513928599775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198568907876669186127516921517033816569656251113358092291201762194414887259396424605578523209050648029231268049387628390177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082P02AtanDown ^ 2)) * q11EdgeS001G028082P02AtanH1)) = N3.frac (198568907876669186127516921517033816569656251113358092291201762194414887259396424605578523209050648029231268049387628390177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198568907876669186127516921517033816569656251113358092291201762194414887259396424605578523209050648029231268049387628390177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198568907876669186127516921517033816569656251113358092291201762194414887259396424605578523209050648029231268049387628390177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082P02AtanDown ^ 2)) * q11EdgeS001G028082P02AtanH1)) = q11EdgeS001G028082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P02AtanDown ^ 2) 0 5 q11EdgeS001G028082P02AtanH1 q11EdgeS001G028082P02AtanH0 q11EdgeS001G028082P02AtanH1_exact hBridge33
theorem q11EdgeS001G028082P02AtanP0_exact : (q11EdgeS001G028082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G028082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G028082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_473ec57197343c5e : q11EdgeS001G028082P02AtanP1 = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G028082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P02AtanP1_exact : (q11EdgeS001G028082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G028082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G028082P02AtanP1 = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_473ec57197343c5e
  have hBridge2 : q11EdgeS001G028082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082P02AtanDown = N3.frac (69520268835) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69520268835 : Int) * (69520268835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4833067778890672257225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P02AtanDown ^ 2) = (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) := pow_two q11EdgeS001G028082P02AtanDown
  have hBridge10 : (q11EdgeS001G028082P02AtanDown ^ 2) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4833067778890672257225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4833067778890672257225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P02AtanP0 * (q11EdgeS001G028082P02AtanDown ^ 2)) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4833067778890672257225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4833067778890672257225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P02AtanP0 * (q11EdgeS001G028082P02AtanDown ^ 2)) = q11EdgeS001G028082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P02AtanDown ^ 2) 0 q11EdgeS001G028082P02AtanP0 q11EdgeS001G028082P02AtanP1 q11EdgeS001G028082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0b66325e6667ab3b : q11EdgeS001G028082P02AtanP2 = N3.frac (23358544155351216059098647461890276564700625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G028082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P02AtanP2_exact : (q11EdgeS001G028082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G028082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G028082P02AtanP2 = N3.frac (23358544155351216059098647461890276564700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b66325e6667ab3b
  have hBridge2 : q11EdgeS001G028082P02AtanP1 = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_473ec57197343c5e
  have hBridge3 : q11EdgeS001G028082P02AtanDown = N3.frac (69520268835) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69520268835 : Int) * (69520268835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4833067778890672257225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P02AtanDown ^ 2) = (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) := pow_two q11EdgeS001G028082P02AtanDown
  have hBridge10 : (q11EdgeS001G028082P02AtanDown ^ 2) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4833067778890672257225 : Int) * (4833067778890672257225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (23358544155351216059098647461890276564700625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P02AtanP1 * (q11EdgeS001G028082P02AtanDown ^ 2)) = N3.frac (23358544155351216059098647461890276564700625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23358544155351216059098647461890276564700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (23358544155351216059098647461890276564700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P02AtanP1 * (q11EdgeS001G028082P02AtanDown ^ 2)) = q11EdgeS001G028082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P02AtanDown ^ 2) 1 q11EdgeS001G028082P02AtanP1 q11EdgeS001G028082P02AtanP2 q11EdgeS001G028082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_63f2c98317d25b65 : q11EdgeS001G028082P02AtanP3 = N3.frac (112893427119022995856682315441449439970189452697122674425118265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G028082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P02AtanP3_exact : (q11EdgeS001G028082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G028082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G028082P02AtanP3 = N3.frac (112893427119022995856682315441449439970189452697122674425118265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_63f2c98317d25b65
  have hBridge2 : q11EdgeS001G028082P02AtanP2 = N3.frac (23358544155351216059098647461890276564700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b66325e6667ab3b
  have hBridge3 : q11EdgeS001G028082P02AtanDown = N3.frac (69520268835) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69520268835 : Int) * (69520268835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4833067778890672257225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P02AtanDown ^ 2) = (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) := pow_two q11EdgeS001G028082P02AtanDown
  have hBridge10 : (q11EdgeS001G028082P02AtanDown ^ 2) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23358544155351216059098647461890276564700625 : Int) * (4833067778890672257225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (112893427119022995856682315441449439970189452697122674425118265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P02AtanP2 * (q11EdgeS001G028082P02AtanDown ^ 2)) = N3.frac (112893427119022995856682315441449439970189452697122674425118265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112893427119022995856682315441449439970189452697122674425118265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (112893427119022995856682315441449439970189452697122674425118265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P02AtanP2 * (q11EdgeS001G028082P02AtanDown ^ 2)) = q11EdgeS001G028082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P02AtanDown ^ 2) 2 q11EdgeS001G028082P02AtanP2 q11EdgeS001G028082P02AtanP3 q11EdgeS001G028082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2fbb8a685717781b : q11EdgeS001G028082P02AtanP4 = N3.frac (545621585057492455673925045198854194430043169409879567621857380124381396131795875390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G028082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P02AtanP4_exact : (q11EdgeS001G028082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G028082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G028082P02AtanP4 = N3.frac (545621585057492455673925045198854194430043169409879567621857380124381396131795875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2fbb8a685717781b
  have hBridge2 : q11EdgeS001G028082P02AtanP3 = N3.frac (112893427119022995856682315441449439970189452697122674425118265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_63f2c98317d25b65
  have hBridge3 : q11EdgeS001G028082P02AtanDown = N3.frac (69520268835) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69520268835 : Int) * (69520268835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4833067778890672257225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P02AtanDown ^ 2) = (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) := pow_two q11EdgeS001G028082P02AtanDown
  have hBridge10 : (q11EdgeS001G028082P02AtanDown ^ 2) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112893427119022995856682315441449439970189452697122674425118265625 : Int) * (4833067778890672257225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (545621585057492455673925045198854194430043169409879567621857380124381396131795875390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P02AtanP3 * (q11EdgeS001G028082P02AtanDown ^ 2)) = N3.frac (545621585057492455673925045198854194430043169409879567621857380124381396131795875390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (545621585057492455673925045198854194430043169409879567621857380124381396131795875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (545621585057492455673925045198854194430043169409879567621857380124381396131795875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P02AtanP3 * (q11EdgeS001G028082P02AtanDown ^ 2)) = q11EdgeS001G028082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P02AtanDown ^ 2) 3 q11EdgeS001G028082P02AtanP3 q11EdgeS001G028082P02AtanP4 q11EdgeS001G028082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1e4bcf951cf1534b : q11EdgeS001G028082P02AtanP5 = N3.frac (2637026102208623073749579547631278888202712331560549785186261498099812095829644115973236366708362797353515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G028082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P02AtanP5_exact : (q11EdgeS001G028082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G028082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G028082P02AtanP5 = N3.frac (2637026102208623073749579547631278888202712331560549785186261498099812095829644115973236366708362797353515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e4bcf951cf1534b
  have hBridge2 : q11EdgeS001G028082P02AtanP4 = N3.frac (545621585057492455673925045198854194430043169409879567621857380124381396131795875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2fbb8a685717781b
  have hBridge3 : q11EdgeS001G028082P02AtanDown = N3.frac (69520268835) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69520268835 : Int) * (69520268835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4833067778890672257225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P02AtanDown ^ 2) = (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) := pow_two q11EdgeS001G028082P02AtanDown
  have hBridge10 : (q11EdgeS001G028082P02AtanDown ^ 2) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (545621585057492455673925045198854194430043169409879567621857380124381396131795875390625 : Int) * (4833067778890672257225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2637026102208623073749579547631278888202712331560549785186261498099812095829644115973236366708362797353515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P02AtanP4 * (q11EdgeS001G028082P02AtanDown ^ 2)) = N3.frac (2637026102208623073749579547631278888202712331560549785186261498099812095829644115973236366708362797353515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2637026102208623073749579547631278888202712331560549785186261498099812095829644115973236366708362797353515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2637026102208623073749579547631278888202712331560549785186261498099812095829644115973236366708362797353515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P02AtanP4 * (q11EdgeS001G028082P02AtanDown ^ 2)) = q11EdgeS001G028082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P02AtanDown ^ 2) 4 q11EdgeS001G028082P02AtanP4 q11EdgeS001G028082P02AtanP5 q11EdgeS001G028082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_49da952c06f8b343 : q11EdgeS001G028082P02AtanP6 = N3.frac (12744925886678156802301808423660305879587638871237543838466919658682046463780570841858490928158302271447815378210102268008056640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G028082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P02AtanP6_exact : (q11EdgeS001G028082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G028082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G028082P02AtanP6 = N3.frac (12744925886678156802301808423660305879587638871237543838466919658682046463780570841858490928158302271447815378210102268008056640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_49da952c06f8b343
  have hBridge2 : q11EdgeS001G028082P02AtanP5 = N3.frac (2637026102208623073749579547631278888202712331560549785186261498099812095829644115973236366708362797353515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e4bcf951cf1534b
  have hBridge3 : q11EdgeS001G028082P02AtanDown = N3.frac (69520268835) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69520268835 : Int) * (69520268835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4833067778890672257225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P02AtanDown ^ 2) = (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanDown) := pow_two q11EdgeS001G028082P02AtanDown
  have hBridge10 : (q11EdgeS001G028082P02AtanDown ^ 2) = N3.frac (4833067778890672257225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2637026102208623073749579547631278888202712331560549785186261498099812095829644115973236366708362797353515625 : Int) * (4833067778890672257225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12744925886678156802301808423660305879587638871237543838466919658682046463780570841858490928158302271447815378210102268008056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P02AtanP5 * (q11EdgeS001G028082P02AtanDown ^ 2)) = N3.frac (12744925886678156802301808423660305879587638871237543838466919658682046463780570841858490928158302271447815378210102268008056640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12744925886678156802301808423660305879587638871237543838466919658682046463780570841858490928158302271447815378210102268008056640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12744925886678156802301808423660305879587638871237543838466919658682046463780570841858490928158302271447815378210102268008056640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P02AtanP5 * (q11EdgeS001G028082P02AtanDown ^ 2)) = q11EdgeS001G028082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P02AtanDown ^ 2) 5 q11EdgeS001G028082P02AtanP5 q11EdgeS001G028082P02AtanP6 q11EdgeS001G028082P02AtanP5_exact hBridge19
def q11EdgeS001G028082P02AtanSeries : QI := ⟨((216953017791691183341890729133252205901004091301721229036189324430290823683290310972185273989686789284080523400835004154642492709117498869496200172752092948585 : Rat) / (1001 * 2 ^ 520)), ((216953017794816190089480821655360911547099987381709653735621124337120346278857922674779899673329023560989373221938174542158564797116503146702078478518982383511 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G028082P02AtanShifted : QI := ⟨((216953017791691183341890729133252205901004091301721229036189324430290823683290310972185273989686789284080523400835004154642492709117498869496200172752092948585 : Rat) / (1001 * 2 ^ 520)), ((216953017794816190089480821655360911547099987381709653735621124337120346278857922674779899673329023560989373221938174542158564797116503146702078478518982383511 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G028082P02AtanPositive : QI := ⟨((494006925205347721808553734980338710157845539497455816916432787184313130840969447412474145713072384165616384294272592775230131535909012211978486202089791254348740963258843673 : Rat) / (95462799072265625 * 2 ^ 520)), ((494006925205645745677569356992151450145966391284039680291681559018251552508314232769873747411003184465007706937729858668341051117060610677368098026195643413473779730672795111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G028082P02AtanValue : QI := ⟨((1657680978925 : Rat) / 1099511627776), ((1657680978927 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5429a10bda364ae4 : q11EdgeS001G028082P02AtanSeries.lo = N3.frac (216953017791691183341890729133252205901004091301721229036189324430290823683290310972185273989686789284080523400835004154642492709117498869496200172752092948585) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_59622ebdc0b0ef36 : q11EdgeS001G028082P02AtanSeries.hi = N3.frac (216953017794816190089480821655360911547099987381709653735621124337120346278857922674779899673329023560989373221938174542158564797116503146702078478518982383511) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P02AtanSeries_exact : atser q11EdgeS001G028082P02AtanRatio = q11EdgeS001G028082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G028082P02AtanRatio q11EdgeS001G028082P02AtanDown q11EdgeS001G028082P02AtanUp q11EdgeS001G028082P02AtanH0 q11EdgeS001G028082P02AtanP6 q11EdgeS001G028082P02AtanSeries
    q11EdgeS001G028082P02AtanDown_exact q11EdgeS001G028082P02AtanUp_exact q11EdgeS001G028082P02AtanH0_exact q11EdgeS001G028082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P02AtanDown = N3.frac (69520268835) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G028082P02AtanUp = N3.frac (17380067209) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G028082P02AtanH0 = N3.frac (198568907876669186127516921517033816569656251113358092291201762194414887259396424605578523209050648029231268049387628390177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_57da1a867621cd9d
  have hBridge7 : q11EdgeS001G028082P02AtanP6 = N3.frac (12744925886678156802301808423660305879587638871237543838466919658682046463780570841858490928158302271447815378210102268008056640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_49da952c06f8b343
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (69520268835 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69520268835 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G028082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (69520268835 : Int) * (198568907876669186127516921517033816569656251113358092291201762194414887259396424605578523209050648029231268049387628390177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (13804563857858390843945628974875786959708580080938922635707087612981462497799455818417627774195487956123120693181373982808183313233795 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanH0) = N3.frac (13804563857858390843945628974875786959708580080938922635707087612981462497799455818417627774195487956123120693181373982808183313233795) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (69520268835 : Int) * (12744925886678156802301808423660305879587638871237543838466919658682046463780570841858490928158302271447815378210102268008056640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (886030673924016206018305668419532039467263793271329996795318068925922311949986375375764560352973845348243269766613510784763317602156982421875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanP6) = N3.frac (886030673924016206018305668419532039467263793271329996795318068925922311949986375375764560352973845348243269766613510784763317602156982421875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (886030673924016206018305668419532039467263793271329996795318068925922311949986375375764560352973845348243269766613510784763317602156982421875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (886030673924016206018305668419532039467263793271329996795318068925922311949986375375764560352973845348243269766613510784763317602156982421875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanP6) / (13 : Rat)) = N3.frac (886030673924016206018305668419532039467263793271329996795318068925922311949986375375764560352973845348243269766613510784763317602156982421875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((13804563857858390843945628974875786959708580080938922635707087612981462497799455818417627774195487956123120693181373982808183313233795 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (886030673924016206018305668419532039467263793271329996795318068925922311949986375375764560352973845348243269766613510784763317602156982421875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (216953017791691183341890729133252205901004091301721229036189324430290823683290310972185273989686789284080523400835004154642492709117498869496200172752092948585 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanH0) - ((q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanP6) / (13 : Rat))) = N3.frac (216953017791691183341890729133252205901004091301721229036189324430290823683290310972185273989686789284080523400835004154642492709117498869496200172752092948585) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((13804563857858390843945628974875786959708580080938922635707087612981462497799455818417627774195487956123120693181373982808183313233795 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (886030673924016206018305668419532039467263793271329996795318068925922311949986375375764560352973845348243269766613510784763317602156982421875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (216953017791691319790614513431747932720077027909655306994813488215110330162272925564221314287588597151822817758807187784106036767598159723047110904927385917335 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanH0) + ((q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanP6) / (13 : Rat))) = N3.frac (216953017791691319790614513431747932720077027909655306994813488215110330162272925564221314287588597151822817758807187784106036767598159723047110904927385917335) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17380067209 : Int) * 1099511627776 - (69520268835 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G028082P02AtanUp - q11EdgeS001G028082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((216953017791691319790614513431747932720077027909655306994813488215110330162272925564221314287588597151822817758807187784106036767598159723047110904927385917335 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (216953017794816190089480821655360911547099987381709653735621124337120346278857922674779899673329023560989373221938174542158564797116503146702078478518982383511 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanH0) + ((q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G028082P02AtanUp - q11EdgeS001G028082P02AtanDown)) = N3.frac (216953017794816190089480821655360911547099987381709653735621124337120346278857922674779899673329023560989373221938174542158564797116503146702078478518982383511) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G028082P02AtanSeries.lo = N3.frac (216953017791691183341890729133252205901004091301721229036189324430290823683290310972185273989686789284080523400835004154642492709117498869496200172752092948585) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5429a10bda364ae4
  have hBridge52 : q11EdgeS001G028082P02AtanSeries.hi = N3.frac (216953017794816190089480821655360911547099987381709653735621124337120346278857922674779899673329023560989373221938174542158564797116503146702078478518982383511) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59622ebdc0b0ef36
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (216953017791691183341890729133252205901004091301721229036189324430290823683290310972185273989686789284080523400835004154642492709117498869496200172752092948585 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (216953017791691183341890729133252205901004091301721229036189324430290823683290310972185273989686789284080523400835004154642492709117498869496200172752092948585 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanH0) - ((q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanP6) / (13 : Rat))) = q11EdgeS001G028082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (216953017794816190089480821655360911547099987381709653735621124337120346278857922674779899673329023560989373221938174542158564797116503146702078478518982383511 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (216953017794816190089480821655360911547099987381709653735621124337120346278857922674779899673329023560989373221938174542158564797116503146702078478518982383511 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanH0) + ((q11EdgeS001G028082P02AtanDown * q11EdgeS001G028082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G028082P02AtanUp - q11EdgeS001G028082P02AtanDown)) = q11EdgeS001G028082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_72b57a5048379d26 : q11EdgeS001G028082P02AtanShifted.lo = N3.frac (216953017791691183341890729133252205901004091301721229036189324430290823683290310972185273989686789284080523400835004154642492709117498869496200172752092948585) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7bfe3c9052579fae : q11EdgeS001G028082P02AtanShifted.hi = N3.frac (216953017794816190089480821655360911547099987381709653735621124337120346278857922674779899673329023560989373221938174542158564797116503146702078478518982383511) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P02AtanShifted_exact : atanS q11EdgeS001G028082P02AtanReduced = q11EdgeS001G028082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G028082P02AtanReduced q11EdgeS001G028082P02AtanRatio q11EdgeS001G028082P02AtanIndex q11EdgeS001G028082P02AtanSeries q11EdgeS001G028082P02AtanShifted
    q11EdgeS001G028082P02AtanIndex_exact q11EdgeS001G028082P02AtanRatio_exact q11EdgeS001G028082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P02AtanSeries.lo = N3.frac (216953017791691183341890729133252205901004091301721229036189324430290823683290310972185273989686789284080523400835004154642492709117498869496200172752092948585) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5429a10bda364ae4
  have hBridge5 : q11EdgeS001G028082P02AtanSeries.hi = N3.frac (216953017794816190089480821655360911547099987381709653735621124337120346278857922674779899673329023560989373221938174542158564797116503146702078478518982383511) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59622ebdc0b0ef36
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (216953017791691183341890729133252205901004091301721229036189324430290823683290310972185273989686789284080523400835004154642492709117498869496200172752092948585 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (216953017791691183341890729133252205901004091301721229036189324430290823683290310972185273989686789284080523400835004154642492709117498869496200172752092948585 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G028082P02AtanSeries.lo) = N3.frac (216953017791691183341890729133252205901004091301721229036189324430290823683290310972185273989686789284080523400835004154642492709117498869496200172752092948585) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (216953017794816190089480821655360911547099987381709653735621124337120346278857922674779899673329023560989373221938174542158564797116503146702078478518982383511 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (216953017794816190089480821655360911547099987381709653735621124337120346278857922674779899673329023560989373221938174542158564797116503146702078478518982383511 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G028082P02AtanSeries.hi) = N3.frac (216953017794816190089480821655360911547099987381709653735621124337120346278857922674779899673329023560989373221938174542158564797116503146702078478518982383511) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G028082P02AtanShifted.lo = N3.frac (216953017791691183341890729133252205901004091301721229036189324430290823683290310972185273989686789284080523400835004154642492709117498869496200172752092948585) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72b57a5048379d26
  have hBridge17 : q11EdgeS001G028082P02AtanShifted.hi = N3.frac (216953017794816190089480821655360911547099987381709653735621124337120346278857922674779899673329023560989373221938174542158564797116503146702078478518982383511) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bfe3c9052579fae
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (216953017791691183341890729133252205901004091301721229036189324430290823683290310972185273989686789284080523400835004154642492709117498869496200172752092948585 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (216953017791691183341890729133252205901004091301721229036189324430290823683290310972185273989686789284080523400835004154642492709117498869496200172752092948585 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G028082P02AtanSeries.lo) = q11EdgeS001G028082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (216953017794816190089480821655360911547099987381709653735621124337120346278857922674779899673329023560989373221938174542158564797116503146702078478518982383511 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (216953017794816190089480821655360911547099987381709653735621124337120346278857922674779899673329023560989373221938174542158564797116503146702078478518982383511 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G028082P02AtanSeries.hi) = q11EdgeS001G028082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G028082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7d0738565463cab5 : q11EdgeS001G028082P02AtanPositive.lo = N3.frac (494006925205347721808553734980338710157845539497455816916432787184313130840969447412474145713072384165616384294272592775230131535909012211978486202089791254348740963258843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ff8ef0f1a3e7a79 : q11EdgeS001G028082P02AtanPositive.hi = N3.frac (494006925205645745677569356992151450145966391284039680291681559018251552508314232769873747411003184465007706937729858668341051117060610677368098026195643413473779730672795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P02AtanPositive_exact : atanP q11EdgeS001G028082P02AtanMagnitude = q11EdgeS001G028082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G028082P02AtanMagnitude q11EdgeS001G028082P02AtanReduced q11EdgeS001G028082P02AtanShifted q11EdgeS001G028082P02AtanPositive
    q11EdgeS001G028082P02AtanReduced_exact q11EdgeS001G028082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P02AtanMagnitude = N3.frac (9523009627722798656581) (602123863650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt7 : (1 : Int) * 602123863650000000000 < (9523009627722798656581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8920885764072798656580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G028082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G028082P02AtanShifted.lo = N3.frac (216953017791691183341890729133252205901004091301721229036189324430290823683290310972185273989686789284080523400835004154642492709117498869496200172752092948585) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72b57a5048379d26
  have hBridge24 : q11EdgeS001G028082P02AtanShifted.hi = N3.frac (216953017794816190089480821655360911547099987381709653735621124337120346278857922674779899673329023560989373221938174542158564797116503146702078478518982383511) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bfe3c9052579fae
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (216953017794816190089480821655360911547099987381709653735621124337120346278857922674779899673329023560989373221938174542158564797116503146702078478518982383511 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (494006925205347721808553734980338710157845539497455816916432787184313130840969447412474145713072384165616384294272592775230131535909012211978486202089791254348740963258843673 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082P02AtanShifted.hi) = N3.frac (494006925205347721808553734980338710157845539497455816916432787184313130840969447412474145713072384165616384294272592775230131535909012211978486202089791254348740963258843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (216953017791691183341890729133252205901004091301721229036189324430290823683290310972185273989686789284080523400835004154642492709117498869496200172752092948585 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (494006925205645745677569356992151450145966391284039680291681559018251552508314232769873747411003184465007706937729858668341051117060610677368098026195643413473779730672795111 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082P02AtanShifted.lo) = N3.frac (494006925205645745677569356992151450145966391284039680291681559018251552508314232769873747411003184465007706937729858668341051117060610677368098026195643413473779730672795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G028082P02AtanPositive.lo = N3.frac (494006925205347721808553734980338710157845539497455816916432787184313130840969447412474145713072384165616384294272592775230131535909012211978486202089791254348740963258843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d0738565463cab5
  have hBridge46 : q11EdgeS001G028082P02AtanPositive.hi = N3.frac (494006925205645745677569356992151450145966391284039680291681559018251552508314232769873747411003184465007706937729858668341051117060610677368098026195643413473779730672795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ff8ef0f1a3e7a79
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (494006925205347721808553734980338710157845539497455816916432787184313130840969447412474145713072384165616384294272592775230131535909012211978486202089791254348740963258843673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (494006925205347721808553734980338710157845539497455816916432787184313130840969447412474145713072384165616384294272592775230131535909012211978486202089791254348740963258843673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082P02AtanShifted.hi) = q11EdgeS001G028082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (494006925205645745677569356992151450145966391284039680291681559018251552508314232769873747411003184465007706937729858668341051117060610677368098026195643413473779730672795111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (494006925205645745677569356992151450145966391284039680291681559018251552508314232769873747411003184465007706937729858668341051117060610677368098026195643413473779730672795111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082P02AtanShifted.lo) = q11EdgeS001G028082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G028082P02AtanValue_exact : atanI q11EdgeS001G028082P02AtanArgument = q11EdgeS001G028082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G028082P02AtanArgument q11EdgeS001G028082P02AtanMagnitude q11EdgeS001G028082P02AtanPositive q11EdgeS001G028082P02AtanValue
    q11EdgeS001G028082P02AtanMagnitude_exact q11EdgeS001G028082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P02AtanArgument = N3.frac (9523009627722798656581) (602123863650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt7 : (0 : Int) * 602123863650000000000 ≤ (9523009627722798656581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9523009627722798656581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G028082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082P02AtanPositive.lo = N3.frac (494006925205347721808553734980338710157845539497455816916432787184313130840969447412474145713072384165616384294272592775230131535909012211978486202089791254348740963258843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d0738565463cab5
  have hBridge10 : q11EdgeS001G028082P02AtanPositive.hi = N3.frac (494006925205645745677569356992151450145966391284039680291681559018251552508314232769873747411003184465007706937729858668341051117060610677368098026195643413473779730672795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ff8ef0f1a3e7a79
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1657680978925 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (494006925205347721808553734980338710157845539497455816916432787184313130840969447412474145713072384165616384294272592775230131535909012211978486202089791254348740963258843673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 300709955420277418776983748118289646874191718346916652660903551744240999720404884722038026553029630391483564118851587698394143016974892319136096179962935288901416527748661248 rfl
  have hInt13 : (494006925205347721808553734980338710157845539497455816916432787184313130840969447412474145713072384165616384294272592775230131535909012211978486202089791254348740963258843673 : Int) * 1099511627776 < ((1657680978925 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26956444430126382411336540534153028262694150461994132766373914202181993299703038221777309688793375739320192962317175409628504363268235525502089431733602311098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G028082P02AtanPositive.lo) = N3.frac (1657680978925) 1099511627776 := root129_rdn_cert (1657680978925 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1657680978927 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (494006925205645745677569356992151450145966391284039680291681559018251552508314232769873747411003184465007706937729858668341051117060610677368098026195643413473779730672795111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 300724264907341586570025104299251623011767227592572495312080854208350938840062951164170378501347925977985505466516437782597652941607459237900013775441944767319828135344603135 rfl
  have hInt17 : (494006925205645745677569356992151450145966391284039680291681559018251552508314232769873747411003184465007706937729858668341051117060610677368098026195643413473779730672795111 : Int) * 1099511627776 ≤ (1657680978927 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26942134943062214618295184353191052125118641216338290115196611738072054180044971779644957740475080152818251614652325325424994438635668606738171836254592832680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G028082P02AtanPositive.hi) = N3.frac (1657680978927) 1099511627776 := root129_rup_cert (1657680978927 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G028082P02AtanValue.lo = N3.frac (1657680978925) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G028082P02AtanValue.hi = N3.frac (1657680978927) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1657680978925 : Int) * 1099511627776 = (1657680978925 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G028082P02AtanPositive.lo) = q11EdgeS001G028082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1657680978927 : Int) * 1099511627776 = (1657680978927 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G028082P02AtanPositive.hi) = q11EdgeS001G028082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G028082P02 : EV := ⟨⟨((-545410608289 : Rat) / 1099511627776), ((-272705304143 : Rat) / 549755813888)⟩, ⟨((1415085424281 : Rat) / 2199023255552), ((1415085424283 : Rat) / 2199023255552)⟩, ⟨((1657680978925 : Rat) / 1099511627776), ((1657680978927 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G028082P02AtU_exact : edge q11EdgeS001G028082P02U q11EdgeS001G028082Y = q11EdgeS001G028082P02 := by
  refine q11Edge082_exact q11EdgeS001G028082P02U q11EdgeS001G028082Y q11EdgeS001G028082P02LogArgument q11EdgeS001G028082P02AtanArgument q11EdgeS001G028082P02LogValue q11EdgeS001G028082P02AtanValue q11EdgeS001G028082P02
    q11EdgeS001G028082P02LogArgument_exact q11EdgeS001G028082P02AtanArgument_exact q11EdgeS001G028082P02LogValue_exact q11EdgeS001G028082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P02U = N3.frac (9523009627722798656581) (5013827087476470845000) := rfl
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
  have hInt18 : (0 : Int) * 5013827087476470845000 ≤ (9523009627722798656581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9523009627722798656581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G028082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002765417495294169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002765417495294168 rfl
  have hInt22 : (0 : Int) * 1002765417495294169 ≤ (120424772730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120424772730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G028082P02LogValue.lo = N3.frac (1415085424281) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G028082P02LogValue.hi = N3.frac (1415085424283) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1415085424281 : Int) * (2199023255552 : Int) = (1415085424281 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P02LogValue.lo) = N3.frac (1415085424281) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1415085424283 : Int) * (2199023255552 : Int) = (1415085424283 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P02LogValue.hi) = N3.frac (1415085424283) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G028082P02AtanValue.lo = N3.frac (1657680978925) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G028082P02AtanValue.hi = N3.frac (1657680978927) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1415085424281 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-783937831271 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P02LogValue.lo) - (1 : Rat)) = N3.frac (-783937831271) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9523009627722798656581 : Int) * (-783937831271 : Int) * (11025522364677311205771512381440000 : Int) = (-7465447514729863857202701451744451 : Int) * 5013827087476470845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7465447514729863857202701451744451) (11025522364677311205771512381440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8613689347404149379508994048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (120424772730000000 : Int) * (1657680978925 : Int) * (8613689347404149379508994048 : Int) = (1559576993327242536837890625 : Int) * 1002765417495294169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G028082Y * q11EdgeS001G028082P02AtanValue.lo) = N3.frac (1559576993327242536837890625) (8613689347404149379508994048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8613689347404149379508994048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7465447514729863857202701451744451 : Int) * 8613689347404149379508994048 + (1559576993327242536837890625 : Int) * 11025522364677311205771512381440000) * (11025522364677311205771512381440000 : Int) = (-5469188963270993410050201451744451 : Int) * 11025522364677311205771512381440000 * 8613689347404149379508994048 := rfl
  have hBridge57 : ((q11EdgeS001G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P02AtanValue.lo)) = N3.frac (-5469188963270993410050201451744451) (11025522364677311205771512381440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1415085424283 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-783937831269 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P02LogValue.hi) - (1 : Rat)) = N3.frac (-783937831269) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9523009627722798656581 : Int) * (-783937831269 : Int) * (11025522364677311205771512381440000 : Int) = (-7465447514710817837947255854431289 : Int) * 5013827087476470845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7465447514710817837947255854431289) (11025522364677311205771512381440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8613689347404149379508994048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (120424772730000000 : Int) * (1657680978927 : Int) * (8613689347404149379508994048 : Int) = (1559576993329124173911796875 : Int) * 1002765417495294169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G028082Y * q11EdgeS001G028082P02AtanValue.hi) = N3.frac (1559576993329124173911796875) (8613689347404149379508994048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8613689347404149379508994048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7465447514710817837947255854431289 : Int) * 8613689347404149379508994048 + (1559576993329124173911796875 : Int) * 11025522364677311205771512381440000) * (11025522364677311205771512381440000 : Int) = (-5469188963249538895340155854431289 : Int) * 11025522364677311205771512381440000 * 8613689347404149379508994048 := rfl
  have hBridge77 : ((q11EdgeS001G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P02AtanValue.hi)) = N3.frac (-5469188963249538895340155854431289) (11025522364677311205771512381440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11025522364677311205771512381440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-545410608289 : Int) * 11025522364677311205771512381440000 ≤ (-5469188963270993410050201451744451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2002150247930579424425759970689024 rfl
  have hInt80 : (-5469188963270993410050201451744451 : Int) * 1099511627776 < ((-545410608289 : Int)+1) * 11025522364677311205771512381440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9023372116746731781345752410750975 rfl
  have hBridge81 : (rdn ((q11EdgeS001G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P02AtanValue.lo))) = N3.frac (-545410608289) 1099511627776 := root129_rdn_cert (-545410608289 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11025522364677311205771512381440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-545410608286 : Int)-1) * 11025522364677311205771512381440000 < (-5469188963249538895340155854431289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3540593910562328373859697857396735 rfl
  have hInt84 : (-5469188963249538895340155854431289 : Int) * 1099511627776 ≤ (-545410608286 : Int) * 11025522364677311205771512381440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7484928454114982831911814524043264 rfl
  have hBridge85 : (rup ((q11EdgeS001G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P02AtanValue.hi))) = N3.frac (-545410608286) 1099511627776 := root129_rup_cert (-545410608286 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G028082P02.g.lo = N3.frac (-545410608289) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-545410608289 : Int) * 1099511627776 = (-545410608289 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P02AtanValue.lo))) = q11EdgeS001G028082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G028082P02.g.hi = N3.frac (-272705304143) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-545410608286 : Int) * 549755813888 = (-272705304143 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P02AtanValue.hi))) = q11EdgeS001G028082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G028082P02.l.lo = N3.frac (1415085424281) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1415085424281 : Int) * 2199023255552 = (1415085424281 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P02LogValue.lo) = q11EdgeS001G028082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G028082P02.l.hi = N3.frac (1415085424283) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1415085424283 : Int) * 2199023255552 = (1415085424283 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P02LogValue.hi) = q11EdgeS001G028082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G028082P02.a.lo = N3.frac (1657680978925) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1657680978925 : Int) * 1099511627776 = (1657680978925 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G028082P02AtanValue.lo = q11EdgeS001G028082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G028082P02.a.hi = N3.frac (1657680978927) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1657680978927 : Int) * 1099511627776 = (1657680978927 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G028082P02AtanValue.hi = q11EdgeS001G028082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G028082P02_exact : edge (q11EdgeS001G028082X - pinnedEdge 2) q11EdgeS001G028082Y = q11EdgeS001G028082P02 := by
  rw [q11EdgeS001G028082P02U_exact]
  exact q11EdgeS001G028082P02AtU_exact

end Li2Lean.P0.Q11Data
end
