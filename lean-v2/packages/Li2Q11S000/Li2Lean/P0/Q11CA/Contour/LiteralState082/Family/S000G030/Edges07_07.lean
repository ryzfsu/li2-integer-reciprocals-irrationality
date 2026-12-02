/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G030.Coordinates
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
def q11EdgeS000G030082P07U : Rat := ((1280701902170253803 : Rat) / 1000547441836375625)
def q11EdgeS000G030082P07LogArgument : Rat := ((1643068201956643757741152969435962809 : Rat) / 1001095183365315464316575436094140625)
def q11EdgeS000G030082P07AtanArgument : Rat := ((1280701902170253803 : Rat) / 53580217750000000)
theorem q11EdgeS000G030082P07U_exact : q11EdgeS000G030082X - pinnedEdge 7 = q11EdgeS000G030082P07U := by
  have hBridge1 : q11EdgeS000G030082X = N3.frac (19250542193889411049) (8004379534691005000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8004379534691005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000547441836375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250542193889411049 : Int) * 32 - (36 : Int) * 8004379534691005000) * (1000547441836375625 : Int) = (1280701902170253803 : Int) * 8004379534691005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G030082X - pinnedEdge 7) = N3.frac (1280701902170253803) (1000547441836375625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G030082P07U = N3.frac (1280701902170253803) (1000547441836375625) := rfl
  have hInt9 : (1000547441836375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1000547441836375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1280701902170253803 : Int) * 1000547441836375625 = (1280701902170253803 : Int) * 1000547441836375625 := rfl
  have hBridge12 : (q11EdgeS000G030082X - pinnedEdge 7) = q11EdgeS000G030082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G030082P07LogArgument_exact : q11EdgeS000G030082P07U ^ 2 + q11EdgeS000G030082Y ^ 2 = q11EdgeS000G030082P07LogArgument := by
  have hBridge1 : q11EdgeS000G030082P07U = N3.frac (1280701902170253803) (1000547441836375625) := rfl
  have hInt2 : (1000547441836375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000547441836375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001095183365315464316575436094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1280701902170253803 : Int) * (1280701902170253803 : Int) * (1001095183365315464316575436094140625 : Int) = (1640197362222506342678652969435962809 : Int) * 1000547441836375625 * 1000547441836375625 := rfl
  have hBridge6 : (q11EdgeS000G030082P07U * q11EdgeS000G030082P07U) = N3.frac (1640197362222506342678652969435962809) (1001095183365315464316575436094140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P07U ^ 2) = (q11EdgeS000G030082P07U * q11EdgeS000G030082P07U) := pow_two q11EdgeS000G030082P07U
  have hBridge8 : (q11EdgeS000G030082P07U ^ 2) = N3.frac (1640197362222506342678652969435962809) (1001095183365315464316575436094140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
  have hInt10 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2562803669415207588650433116401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85728348400000 : Int) * (85728348400000 : Int) * (2562803669415207588650433116401 : Int) = (7349349719391782560000000000 : Int) * 1600875906938201 * 1600875906938201 := rfl
  have hBridge14 : (q11EdgeS000G030082Y * q11EdgeS000G030082Y) = N3.frac (7349349719391782560000000000) (2562803669415207588650433116401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G030082Y ^ 2) = (q11EdgeS000G030082Y * q11EdgeS000G030082Y) := pow_two q11EdgeS000G030082Y
  have hBridge16 : (q11EdgeS000G030082Y ^ 2) = N3.frac (7349349719391782560000000000) (2562803669415207588650433116401) := hBridge15.trans hBridge14
  have hInt17 : (1001095183365315464316575436094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2562803669415207588650433116401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1001095183365315464316575436094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1640197362222506342678652969435962809 : Int) * 2562803669415207588650433116401 + (7349349719391782560000000000 : Int) * 1001095183365315464316575436094140625) * (1001095183365315464316575436094140625 : Int) = (1643068201956643757741152969435962809 : Int) * 1001095183365315464316575436094140625 * 2562803669415207588650433116401 := rfl
  have hBridge21 : ((q11EdgeS000G030082P07U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = N3.frac (1643068201956643757741152969435962809) (1001095183365315464316575436094140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G030082P07LogArgument = N3.frac (1643068201956643757741152969435962809) (1001095183365315464316575436094140625) := rfl
  have hInt23 : (1001095183365315464316575436094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1001095183365315464316575436094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1643068201956643757741152969435962809 : Int) * 1001095183365315464316575436094140625 = (1643068201956643757741152969435962809 : Int) * 1001095183365315464316575436094140625 := rfl
  have hBridge26 : ((q11EdgeS000G030082P07U ^ 2) + (q11EdgeS000G030082Y ^ 2)) = q11EdgeS000G030082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G030082P07AtanArgument_exact : q11EdgeS000G030082P07U / q11EdgeS000G030082Y = q11EdgeS000G030082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G030082P07U = N3.frac (1280701902170253803) (1000547441836375625) := rfl
  have hBridge2 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
  have hInt3 : (1000547441836375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53580217750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (85728348400000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1280701902170253803 : Int) * 1600875906938201 * (53580217750000000 : Int) = (1280701902170253803 : Int) * 1000547441836375625 * (85728348400000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G030082P07U / q11EdgeS000G030082Y) = N3.frac (1280701902170253803) (53580217750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G030082P07AtanArgument = N3.frac (1280701902170253803) (53580217750000000) := rfl
  have hInt10 : (53580217750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53580217750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1280701902170253803 : Int) * 53580217750000000 = (1280701902170253803 : Int) * 53580217750000000 := rfl
  have hBridge13 : (q11EdgeS000G030082P07U / q11EdgeS000G030082Y) = q11EdgeS000G030082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G030082P07LogK : Int := 1
def q11EdgeS000G030082P07LogDown : Rat := ((451149057377 : Rat) / 549755813888)
def q11EdgeS000G030082P07LogUp : Rat := ((902298114755 : Rat) / 1099511627776)
def q11EdgeS000G030082P07LogY : Rat := ((-98606756511 : Rat) / 1000904871265)
theorem q11EdgeS000G030082P07LogK_exact : logRed q11EdgeS000G030082P07LogArgument = q11EdgeS000G030082P07LogK := by
  have hBridge1 : q11EdgeS000G030082P07LogArgument = N3.frac (1643068201956643757741152969435962809) (1001095183365315464316575436094140625) := rfl
  have hInt2 : (1001095183365315464316575436094140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (496454941428652766091263795001090089 : Int) * 1643068201956643757741152969435962809 + (-814816953991878469634146887298506912 : Int) * 1001095183365315464316575436094140625 = 1 := rfl
  have hBridge4 : q11EdgeS000G030082P07LogArgument.num = (1643068201956643757741152969435962809 : Int) ∧ q11EdgeS000G030082P07LogArgument.den = (1001095183365315464316575436094140625 : Nat) := N3.canonical hInt2 (496454941428652766091263795001090089) (-814816953991878469634146887298506912) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 120 ≤ 1643068201956643757741152969435962809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1643068201956643757741152969435962809 : Nat) < 2 ^ (120 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1643068201956643757741152969435962809 = 120 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 119 ≤ 1001095183365315464316575436094140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1001095183365315464316575436094140625 : Nat) < 2 ^ (119 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1001095183365315464316575436094140625 = 119 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1001095183365315464316575436094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2002190366730630928633150872188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1643068201956643757741152969435962809 : Int) * 1 * (2002190366730630928633150872188281250 : Int) = (1643068201956643757741152969435962809 : Int) * 1001095183365315464316575436094140625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G030082P07LogArgument / pow2z (1 : Int)) = N3.frac (1643068201956643757741152969435962809) (2002190366730630928633150872188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2002190366730630928633150872188281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2002190366730630928633150872188281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1643068201956643757741152969435962809 : Int) * 3 ≤ (4 : Int) * 2002190366730630928633150872188281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3079556861052592441309144580445236573 rfl
  have hBridge42 : (q11EdgeS000G030082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2002190366730630928633150872188281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2002190366730630928633150872188281249 rfl
  have hInt45 : (2 : Int) * 2002190366730630928633150872188281250 ≤ (1643068201956643757741152969435962809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 924823872408669415957157163931325927 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G030082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (120 : Int) - 119 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G030082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G030082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1643068201956643757741152969435962809 : Int) - (Nat.log2 1001095183365315464316575436094140625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G030082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G030082P07LogDown_exact : rdn (q11EdgeS000G030082P07LogArgument / pow2z q11EdgeS000G030082P07LogK) = q11EdgeS000G030082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G030082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G030082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P07LogArgument = N3.frac (1643068201956643757741152969435962809) (1001095183365315464316575436094140625) := rfl
  have hInt10 : (1001095183365315464316575436094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2002190366730630928633150872188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1643068201956643757741152969435962809 : Int) * 1 * (2002190366730630928633150872188281250 : Int) = (1643068201956643757741152969435962809 : Int) * 1001095183365315464316575436094140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P07LogArgument / pow2z q11EdgeS000G030082P07LogK) = N3.frac (1643068201956643757741152969435962809) (2002190366730630928633150872188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2002190366730630928633150872188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902298114754 : Int) * 2002190366730630928633150872188281250 ≤ (1643068201956643757741152969435962809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 666716801068152245214462310860820284 rfl
  have hInt18 : (1643068201956643757741152969435962809 : Int) * 1099511627776 < ((902298114754 : Int)+1) * 2002190366730630928633150872188281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1335473565662478683418688561327460965 rfl
  have hBridge19 : (rdn (q11EdgeS000G030082P07LogArgument / pow2z q11EdgeS000G030082P07LogK)) = N3.frac (902298114754) 1099511627776 := root129_rdn_cert (902298114754 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082P07LogDown = N3.frac (451149057377) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902298114754 : Int) * 549755813888 = (451149057377 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G030082P07LogArgument / pow2z q11EdgeS000G030082P07LogK)) = q11EdgeS000G030082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082P07LogUp_exact : rup (q11EdgeS000G030082P07LogArgument / pow2z q11EdgeS000G030082P07LogK) = q11EdgeS000G030082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G030082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G030082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G030082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P07LogArgument = N3.frac (1643068201956643757741152969435962809) (1001095183365315464316575436094140625) := rfl
  have hInt10 : (1001095183365315464316575436094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2002190366730630928633150872188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1643068201956643757741152969435962809 : Int) * 1 * (2002190366730630928633150872188281250 : Int) = (1643068201956643757741152969435962809 : Int) * 1001095183365315464316575436094140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P07LogArgument / pow2z q11EdgeS000G030082P07LogK) = N3.frac (1643068201956643757741152969435962809) (2002190366730630928633150872188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2002190366730630928633150872188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902298114755 : Int)-1) * 2002190366730630928633150872188281250 < (1643068201956643757741152969435962809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 666716801068152245214462310860820283 rfl
  have hInt18 : (1643068201956643757741152969435962809 : Int) * 1099511627776 ≤ (902298114755 : Int) * 2002190366730630928633150872188281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1335473565662478683418688561327460966 rfl
  have hBridge19 : (rup (q11EdgeS000G030082P07LogArgument / pow2z q11EdgeS000G030082P07LogK)) = N3.frac (902298114755) 1099511627776 := root129_rup_cert (902298114755 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G030082P07LogUp = N3.frac (902298114755) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902298114755 : Int) * 1099511627776 = (902298114755 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G030082P07LogArgument / pow2z q11EdgeS000G030082P07LogK)) = q11EdgeS000G030082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G030082P07LogY_exact : logCoordinate q11EdgeS000G030082P07LogDown = q11EdgeS000G030082P07LogY := by
  have hBridge1 : q11EdgeS000G030082P07LogDown = N3.frac (451149057377) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((451149057377 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-98606756511 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G030082P07LogDown - (1 : Rat)) = N3.frac (-98606756511) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((451149057377 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1000904871265 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G030082P07LogDown + (1 : Rat)) = N3.frac (1000904871265) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-98606756511 : Int) * 549755813888 * (1000904871265 : Int) = (-98606756511 : Int) * 549755813888 * (1000904871265 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G030082P07LogDown - (1 : Rat)) / (q11EdgeS000G030082P07LogDown + (1 : Rat))) = N3.frac (-98606756511) (1000904871265) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G030082P07LogDown = ((q11EdgeS000G030082P07LogDown - (1 : Rat)) / (q11EdgeS000G030082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G030082P07LogDown = N3.frac (-98606756511) (1000904871265) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G030082P07LogY = N3.frac (-98606756511) (1000904871265) := rfl
  have hInt23 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-98606756511 : Int) * 1000904871265 = (-98606756511 : Int) * 1000904871265 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G030082P07LogDown = q11EdgeS000G030082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G030082P07LogH0 : Rat := ((77952445774325403959731697728193294902700774153990135111528014516164732423893722728476229728265105072240897777682985183132 : Rat) / 77699594845132590919958761526816056493115908008497449105403281533463643330744967879719105037987096720027294911394267578125)
def q11EdgeS000G030082P07LogH1 : Rat := ((78013984776153898818030139593651500039533771073824806967303954310450126826259855562883913828753901 : Rat) / 232677507639564769389127339892596506814147216321447979876893520273055407252319990585491673277734375)
def q11EdgeS000G030082P07LogH2 : Rat := ((15591960105343109828631605971929748262645144597455385308239991562908080352 : Rat) / 77418997370959895035864970166520011585733359909661559779132718338189578125)
def q11EdgeS000G030082P07LogH3 : Rat := ((11123868991294123438513056635818979702562855759287 : Rat) / 77279078859776115654739691253979001152946558898125)
def q11EdgeS000G030082P07LogH4 : Rat := ((11107425806408645217740564 : Rat) / 99179245570878616047322275)
def q11EdgeS000G030082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082P07LogP1 : Rat := ((9723292429619640893121 : Rat) / 1001810561322006222700225)
def q11EdgeS000G030082P07LogP2 : Rat := ((94542415671898619250948389798245790545120641 : Rat) / 1003624400776313190321294691610116898090215050625)
def q11EdgeS000G030082P07LogP3 : Rat := ((919263554580525139503052217329448516969353178179384240437932010561 : Rat) / 1005441524298180455011233378785974176438095583242357919209515822573890625)
def q11EdgeS000G030082P07LogP4 : Rat := ((8938268361078061649748058175105953757844908654967973716444813462199311737859293244250881 : Rat) / 1007261937833613720299252553647603925602368901824450129337201386463443321438614677859271312890625)
def q11EdgeS000G030082P07LogP5 : Rat := ((86909397089179071707204130846508661898735618276362217433745865600629363328363524367274070098377406501431089601 : Rat) / 1009085647339384297661802097750857876533972831279187650719523136798229134165519063372975390103728528831523310537587890625)
def q11EdgeS000G030082P07LogP6 : Rat := ((845045482780022122188852587894736703170487974882781940604612199118197310891082507232557760585865273039963627680098363153999815534721 : Rat) / 1010912658783048598315927434723184464560431873641802830638453295748032072351967947981384939535771094077032546432278341126032766399287949462890625)
theorem q11EdgeS000G030082P07LogH6_exact : hsum (q11EdgeS000G030082P07LogY ^ 2) 6 0 = q11EdgeS000G030082P07LogH6 := by
  have hBridge1 : q11EdgeS000G030082P07LogY = N3.frac (-98606756511) (1000904871265) := rfl
  have hInt2 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98606756511 : Int) * (-98606756511 : Int) * (1001810561322006222700225 : Int) = (9723292429619640893121 : Int) * 1000904871265 * 1000904871265 := rfl
  have hBridge6 : (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) = N3.frac (9723292429619640893121) (1001810561322006222700225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P07LogY ^ 2) = (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) := pow_two q11EdgeS000G030082P07LogY
  have hBridge8 : (q11EdgeS000G030082P07LogY ^ 2) = N3.frac (9723292429619640893121) (1001810561322006222700225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G030082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G030082P07LogH5_exact : hsum (q11EdgeS000G030082P07LogY ^ 2) 5 1 = q11EdgeS000G030082P07LogH5 := by
  have hBridge1 : q11EdgeS000G030082P07LogY = N3.frac (-98606756511) (1000904871265) := rfl
  have hInt2 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98606756511 : Int) * (-98606756511 : Int) * (1001810561322006222700225 : Int) = (9723292429619640893121 : Int) * 1000904871265 * 1000904871265 := rfl
  have hBridge6 : (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) = N3.frac (9723292429619640893121) (1001810561322006222700225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P07LogY ^ 2) = (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) := pow_two q11EdgeS000G030082P07LogY
  have hBridge8 : (q11EdgeS000G030082P07LogY ^ 2) = N3.frac (9723292429619640893121) (1001810561322006222700225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9723292429619640893121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1001810561322006222700225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G030082P07LogY ^ 2) * q11EdgeS000G030082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082P07LogY ^ 2) * q11EdgeS000G030082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G030082P07LogY ^ 2) * q11EdgeS000G030082P07LogH6)) = q11EdgeS000G030082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P07LogY ^ 2) 5 0 q11EdgeS000G030082P07LogH6 q11EdgeS000G030082P07LogH5 q11EdgeS000G030082P07LogH6_exact hBridge32
theorem q11EdgeS000G030082P07LogH4_exact : hsum (q11EdgeS000G030082P07LogY ^ 2) 4 2 = q11EdgeS000G030082P07LogH4 := by
  have hBridge1 : q11EdgeS000G030082P07LogY = N3.frac (-98606756511) (1000904871265) := rfl
  have hInt2 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98606756511 : Int) * (-98606756511 : Int) * (1001810561322006222700225 : Int) = (9723292429619640893121 : Int) * 1000904871265 * 1000904871265 := rfl
  have hBridge6 : (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) = N3.frac (9723292429619640893121) (1001810561322006222700225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P07LogY ^ 2) = (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) := pow_two q11EdgeS000G030082P07LogY
  have hBridge8 : (q11EdgeS000G030082P07LogY ^ 2) = N3.frac (9723292429619640893121) (1001810561322006222700225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P07LogH4 = N3.frac (11107425806408645217740564) (99179245570878616047322275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11019916174542068449702475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9723292429619640893121 : Int) * (1 : Int) * (11019916174542068449702475 : Int) = (9723292429619640893121 : Int) * 1001810561322006222700225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G030082P07LogY ^ 2) * q11EdgeS000G030082P07LogH5) = N3.frac (9723292429619640893121) (11019916174542068449702475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11019916174542068449702475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99179245570878616047322275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11019916174542068449702475 + (9723292429619640893121 : Int) * 9) * (99179245570878616047322275 : Int) = (11107425806408645217740564 : Int) * 9 * 11019916174542068449702475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082P07LogY ^ 2) * q11EdgeS000G030082P07LogH5)) = N3.frac (11107425806408645217740564) (99179245570878616047322275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99179245570878616047322275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99179245570878616047322275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11107425806408645217740564 : Int) * 99179245570878616047322275 = (11107425806408645217740564 : Int) * 99179245570878616047322275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G030082P07LogY ^ 2) * q11EdgeS000G030082P07LogH5)) = q11EdgeS000G030082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P07LogY ^ 2) 4 1 q11EdgeS000G030082P07LogH5 q11EdgeS000G030082P07LogH4 q11EdgeS000G030082P07LogH5_exact hBridge32
theorem q11EdgeS000G030082P07LogH3_exact : hsum (q11EdgeS000G030082P07LogY ^ 2) 3 3 = q11EdgeS000G030082P07LogH3 := by
  have hBridge1 : q11EdgeS000G030082P07LogY = N3.frac (-98606756511) (1000904871265) := rfl
  have hInt2 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98606756511 : Int) * (-98606756511 : Int) * (1001810561322006222700225 : Int) = (9723292429619640893121 : Int) * 1000904871265 * 1000904871265 := rfl
  have hBridge6 : (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) = N3.frac (9723292429619640893121) (1001810561322006222700225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P07LogY ^ 2) = (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) := pow_two q11EdgeS000G030082P07LogY
  have hBridge8 : (q11EdgeS000G030082P07LogY ^ 2) = N3.frac (9723292429619640893121) (1001810561322006222700225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P07LogH3 = N3.frac (11123868991294123438513056635818979702562855759287) (77279078859776115654739691253979001152946558898125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P07LogH4 = N3.frac (11107425806408645217740564) (99179245570878616047322275) := rfl
  have hInt19 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99179245570878616047322275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11039868408539445093534241607711285878992365556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9723292429619640893121 : Int) * (11107425806408645217740564 : Int) * (11039868408539445093534241607711285878992365556875 : Int) = (12000083250668334996973575443956260510070028916 : Int) * 1001810561322006222700225 * 99179245570878616047322275 := rfl
  have hBridge23 : ((q11EdgeS000G030082P07LogY ^ 2) * q11EdgeS000G030082P07LogH4) = N3.frac (12000083250668334996973575443956260510070028916) (11039868408539445093534241607711285878992365556875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11039868408539445093534241607711285878992365556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77279078859776115654739691253979001152946558898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11039868408539445093534241607711285878992365556875 + (12000083250668334996973575443956260510070028916 : Int) * 7) * (77279078859776115654739691253979001152946558898125 : Int) = (11123868991294123438513056635818979702562855759287 : Int) * 7 * 11039868408539445093534241607711285878992365556875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082P07LogY ^ 2) * q11EdgeS000G030082P07LogH4)) = N3.frac (11123868991294123438513056635818979702562855759287) (77279078859776115654739691253979001152946558898125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77279078859776115654739691253979001152946558898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77279078859776115654739691253979001152946558898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11123868991294123438513056635818979702562855759287 : Int) * 77279078859776115654739691253979001152946558898125 = (11123868991294123438513056635818979702562855759287 : Int) * 77279078859776115654739691253979001152946558898125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G030082P07LogY ^ 2) * q11EdgeS000G030082P07LogH4)) = q11EdgeS000G030082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P07LogY ^ 2) 3 2 q11EdgeS000G030082P07LogH4 q11EdgeS000G030082P07LogH3 q11EdgeS000G030082P07LogH4_exact hBridge32
theorem q11EdgeS000G030082P07LogH2_exact : hsum (q11EdgeS000G030082P07LogY ^ 2) 2 4 = q11EdgeS000G030082P07LogH2 := by
  have hBridge1 : q11EdgeS000G030082P07LogY = N3.frac (-98606756511) (1000904871265) := rfl
  have hInt2 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98606756511 : Int) * (-98606756511 : Int) * (1001810561322006222700225 : Int) = (9723292429619640893121 : Int) * 1000904871265 * 1000904871265 := rfl
  have hBridge6 : (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) = N3.frac (9723292429619640893121) (1001810561322006222700225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P07LogY ^ 2) = (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) := pow_two q11EdgeS000G030082P07LogY
  have hBridge8 : (q11EdgeS000G030082P07LogY ^ 2) = N3.frac (9723292429619640893121) (1001810561322006222700225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P07LogH2 = N3.frac (15591960105343109828631605971929748262645144597455385308239991562908080352) (77418997370959895035864970166520011585733359909661559779132718338189578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P07LogH3 = N3.frac (11123868991294123438513056635818979702562855759287) (77279078859776115654739691253979001152946558898125) := rfl
  have hInt19 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77279078859776115654739691253979001152946558898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77418997370959895035864970166520011585733359909661559779132718338189578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9723292429619640893121 : Int) * (11123868991294123438513056635818979702562855759287 : Int) * (77418997370959895035864970166520011585733359909661559779132718338189578125 : Int) = (108160631151130821458611938625745945498472615523073352413447895270164727 : Int) * 1001810561322006222700225 * 77279078859776115654739691253979001152946558898125 := rfl
  have hBridge23 : ((q11EdgeS000G030082P07LogY ^ 2) * q11EdgeS000G030082P07LogH3) = N3.frac (108160631151130821458611938625745945498472615523073352413447895270164727) (77418997370959895035864970166520011585733359909661559779132718338189578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77418997370959895035864970166520011585733359909661559779132718338189578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77418997370959895035864970166520011585733359909661559779132718338189578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77418997370959895035864970166520011585733359909661559779132718338189578125 + (108160631151130821458611938625745945498472615523073352413447895270164727 : Int) * 5) * (77418997370959895035864970166520011585733359909661559779132718338189578125 : Int) = (15591960105343109828631605971929748262645144597455385308239991562908080352 : Int) * 5 * 77418997370959895035864970166520011585733359909661559779132718338189578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082P07LogY ^ 2) * q11EdgeS000G030082P07LogH3)) = N3.frac (15591960105343109828631605971929748262645144597455385308239991562908080352) (77418997370959895035864970166520011585733359909661559779132718338189578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77418997370959895035864970166520011585733359909661559779132718338189578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77418997370959895035864970166520011585733359909661559779132718338189578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15591960105343109828631605971929748262645144597455385308239991562908080352 : Int) * 77418997370959895035864970166520011585733359909661559779132718338189578125 = (15591960105343109828631605971929748262645144597455385308239991562908080352 : Int) * 77418997370959895035864970166520011585733359909661559779132718338189578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G030082P07LogY ^ 2) * q11EdgeS000G030082P07LogH3)) = q11EdgeS000G030082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P07LogY ^ 2) 2 3 q11EdgeS000G030082P07LogH3 q11EdgeS000G030082P07LogH2 q11EdgeS000G030082P07LogH3_exact hBridge32
theorem q11EdgeS000G030082P07LogH1_exact : hsum (q11EdgeS000G030082P07LogY ^ 2) 1 5 = q11EdgeS000G030082P07LogH1 := by
  have hBridge1 : q11EdgeS000G030082P07LogY = N3.frac (-98606756511) (1000904871265) := rfl
  have hInt2 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98606756511 : Int) * (-98606756511 : Int) * (1001810561322006222700225 : Int) = (9723292429619640893121 : Int) * 1000904871265 * 1000904871265 := rfl
  have hBridge6 : (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) = N3.frac (9723292429619640893121) (1001810561322006222700225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P07LogY ^ 2) = (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) := pow_two q11EdgeS000G030082P07LogY
  have hBridge8 : (q11EdgeS000G030082P07LogY ^ 2) = N3.frac (9723292429619640893121) (1001810561322006222700225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P07LogH1 = N3.frac (78013984776153898818030139593651500039533771073824806967303954310450126826259855562883913828753901) (232677507639564769389127339892596506814147216321447979876893520273055407252319990585491673277734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P07LogH2 = N3.frac (15591960105343109828631605971929748262645144597455385308239991562908080352) (77418997370959895035864970166520011585733359909661559779132718338189578125) := rfl
  have hInt19 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77418997370959895035864970166520011585733359909661559779132718338189578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77559169213188256463042446630865502271382405440482659958964506757685135750773330195163891092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9723292429619640893121 : Int) * (15591960105343109828631605971929748262645144597455385308239991562908080352 : Int) * (77559169213188256463042446630865502271382405440482659958964506757685135750773330195163891092578125 : Int) = (151605187655214118329230987595332589383788544447382336113149184254997025162175122573340912058592 : Int) * 1001810561322006222700225 * 77418997370959895035864970166520011585733359909661559779132718338189578125 := rfl
  have hBridge23 : ((q11EdgeS000G030082P07LogY ^ 2) * q11EdgeS000G030082P07LogH2) = N3.frac (151605187655214118329230987595332589383788544447382336113149184254997025162175122573340912058592) (77559169213188256463042446630865502271382405440482659958964506757685135750773330195163891092578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77559169213188256463042446630865502271382405440482659958964506757685135750773330195163891092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (232677507639564769389127339892596506814147216321447979876893520273055407252319990585491673277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77559169213188256463042446630865502271382405440482659958964506757685135750773330195163891092578125 + (151605187655214118329230987595332589383788544447382336113149184254997025162175122573340912058592 : Int) * 3) * (232677507639564769389127339892596506814147216321447979876893520273055407252319990585491673277734375 : Int) = (78013984776153898818030139593651500039533771073824806967303954310450126826259855562883913828753901 : Int) * 3 * 77559169213188256463042446630865502271382405440482659958964506757685135750773330195163891092578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082P07LogY ^ 2) * q11EdgeS000G030082P07LogH2)) = N3.frac (78013984776153898818030139593651500039533771073824806967303954310450126826259855562883913828753901) (232677507639564769389127339892596506814147216321447979876893520273055407252319990585491673277734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (232677507639564769389127339892596506814147216321447979876893520273055407252319990585491673277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (232677507639564769389127339892596506814147216321447979876893520273055407252319990585491673277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78013984776153898818030139593651500039533771073824806967303954310450126826259855562883913828753901 : Int) * 232677507639564769389127339892596506814147216321447979876893520273055407252319990585491673277734375 = (78013984776153898818030139593651500039533771073824806967303954310450126826259855562883913828753901 : Int) * 232677507639564769389127339892596506814147216321447979876893520273055407252319990585491673277734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G030082P07LogY ^ 2) * q11EdgeS000G030082P07LogH2)) = q11EdgeS000G030082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P07LogY ^ 2) 1 4 q11EdgeS000G030082P07LogH2 q11EdgeS000G030082P07LogH1 q11EdgeS000G030082P07LogH2_exact hBridge32
theorem q11EdgeS000G030082P07LogH0_exact : hsum (q11EdgeS000G030082P07LogY ^ 2) 0 6 = q11EdgeS000G030082P07LogH0 := by
  have hBridge1 : q11EdgeS000G030082P07LogY = N3.frac (-98606756511) (1000904871265) := rfl
  have hInt2 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98606756511 : Int) * (-98606756511 : Int) * (1001810561322006222700225 : Int) = (9723292429619640893121 : Int) * 1000904871265 * 1000904871265 := rfl
  have hBridge6 : (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) = N3.frac (9723292429619640893121) (1001810561322006222700225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P07LogY ^ 2) = (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) := pow_two q11EdgeS000G030082P07LogY
  have hBridge8 : (q11EdgeS000G030082P07LogY ^ 2) = N3.frac (9723292429619640893121) (1001810561322006222700225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G030082P07LogH0 = N3.frac (77952445774325403959731697728193294902700774153990135111528014516164732423893722728476229728265105072240897777682985183132) (77699594845132590919958761526816056493115908008497449105403281533463643330744967879719105037987096720027294911394267578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G030082P07LogH1 = N3.frac (78013984776153898818030139593651500039533771073824806967303954310450126826259855562883913828753901) (232677507639564769389127339892596506814147216321447979876893520273055407252319990585491673277734375) := rfl
  have hInt19 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (232677507639564769389127339892596506814147216321447979876893520273055407252319990585491673277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77699594845132590919958761526816056493115908008497449105403281533463643330744967879719105037987096720027294911394267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9723292429619640893121 : Int) * (78013984776153898818030139593651500039533771073824806967303954310450126826259855562883913828753901 : Int) * (77699594845132590919958761526816056493115908008497449105403281533463643330744967879719105037987096720027294911394267578125 : Int) = (252850929192813039772936201377238409584866145492686006124732982701089093148754848757124690278008352213602866288717605007 : Int) * 1001810561322006222700225 * 232677507639564769389127339892596506814147216321447979876893520273055407252319990585491673277734375 := rfl
  have hBridge23 : ((q11EdgeS000G030082P07LogY ^ 2) * q11EdgeS000G030082P07LogH1) = N3.frac (252850929192813039772936201377238409584866145492686006124732982701089093148754848757124690278008352213602866288717605007) (77699594845132590919958761526816056493115908008497449105403281533463643330744967879719105037987096720027294911394267578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77699594845132590919958761526816056493115908008497449105403281533463643330744967879719105037987096720027294911394267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77699594845132590919958761526816056493115908008497449105403281533463643330744967879719105037987096720027294911394267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77699594845132590919958761526816056493115908008497449105403281533463643330744967879719105037987096720027294911394267578125 + (252850929192813039772936201377238409584866145492686006124732982701089093148754848757124690278008352213602866288717605007 : Int) * 1) * (77699594845132590919958761526816056493115908008497449105403281533463643330744967879719105037987096720027294911394267578125 : Int) = (77952445774325403959731697728193294902700774153990135111528014516164732423893722728476229728265105072240897777682985183132 : Int) * 1 * 77699594845132590919958761526816056493115908008497449105403281533463643330744967879719105037987096720027294911394267578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082P07LogY ^ 2) * q11EdgeS000G030082P07LogH1)) = N3.frac (77952445774325403959731697728193294902700774153990135111528014516164732423893722728476229728265105072240897777682985183132) (77699594845132590919958761526816056493115908008497449105403281533463643330744967879719105037987096720027294911394267578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77699594845132590919958761526816056493115908008497449105403281533463643330744967879719105037987096720027294911394267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77699594845132590919958761526816056493115908008497449105403281533463643330744967879719105037987096720027294911394267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77952445774325403959731697728193294902700774153990135111528014516164732423893722728476229728265105072240897777682985183132 : Int) * 77699594845132590919958761526816056493115908008497449105403281533463643330744967879719105037987096720027294911394267578125 = (77952445774325403959731697728193294902700774153990135111528014516164732423893722728476229728265105072240897777682985183132 : Int) * 77699594845132590919958761526816056493115908008497449105403281533463643330744967879719105037987096720027294911394267578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G030082P07LogY ^ 2) * q11EdgeS000G030082P07LogH1)) = q11EdgeS000G030082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G030082P07LogY ^ 2) 0 5 q11EdgeS000G030082P07LogH1 q11EdgeS000G030082P07LogH0 q11EdgeS000G030082P07LogH1_exact hBridge32
theorem q11EdgeS000G030082P07LogP0_exact : (q11EdgeS000G030082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G030082P07LogP0 := by
  have hBridge1 : q11EdgeS000G030082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G030082P07LogP1_exact : (q11EdgeS000G030082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G030082P07LogP1 := by
  have hBridge1 : q11EdgeS000G030082P07LogP1 = N3.frac (9723292429619640893121) (1001810561322006222700225) := rfl
  have hBridge2 : q11EdgeS000G030082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082P07LogY = N3.frac (-98606756511) (1000904871265) := rfl
  have hInt4 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98606756511 : Int) * (-98606756511 : Int) * (1001810561322006222700225 : Int) = (9723292429619640893121 : Int) * 1000904871265 * 1000904871265 := rfl
  have hBridge8 : (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) = N3.frac (9723292429619640893121) (1001810561322006222700225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P07LogY ^ 2) = (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) := pow_two q11EdgeS000G030082P07LogY
  have hBridge10 : (q11EdgeS000G030082P07LogY ^ 2) = N3.frac (9723292429619640893121) (1001810561322006222700225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9723292429619640893121 : Int) * (1001810561322006222700225 : Int) = (9723292429619640893121 : Int) * 1 * 1001810561322006222700225 := rfl
  have hBridge15 : (q11EdgeS000G030082P07LogP0 * (q11EdgeS000G030082P07LogY ^ 2)) = N3.frac (9723292429619640893121) (1001810561322006222700225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9723292429619640893121 : Int) * 1001810561322006222700225 = (9723292429619640893121 : Int) * 1001810561322006222700225 := rfl
  have hBridge19 : (q11EdgeS000G030082P07LogP0 * (q11EdgeS000G030082P07LogY ^ 2)) = q11EdgeS000G030082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P07LogY ^ 2) 0 q11EdgeS000G030082P07LogP0 q11EdgeS000G030082P07LogP1 q11EdgeS000G030082P07LogP0_exact hBridge19
theorem q11EdgeS000G030082P07LogP2_exact : (q11EdgeS000G030082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G030082P07LogP2 := by
  have hBridge1 : q11EdgeS000G030082P07LogP2 = N3.frac (94542415671898619250948389798245790545120641) (1003624400776313190321294691610116898090215050625) := rfl
  have hBridge2 : q11EdgeS000G030082P07LogP1 = N3.frac (9723292429619640893121) (1001810561322006222700225) := rfl
  have hBridge3 : q11EdgeS000G030082P07LogY = N3.frac (-98606756511) (1000904871265) := rfl
  have hInt4 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98606756511 : Int) * (-98606756511 : Int) * (1001810561322006222700225 : Int) = (9723292429619640893121 : Int) * 1000904871265 * 1000904871265 := rfl
  have hBridge8 : (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) = N3.frac (9723292429619640893121) (1001810561322006222700225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P07LogY ^ 2) = (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) := pow_two q11EdgeS000G030082P07LogY
  have hBridge10 : (q11EdgeS000G030082P07LogY ^ 2) = N3.frac (9723292429619640893121) (1001810561322006222700225) := hBridge9.trans hBridge8
  have hInt11 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1003624400776313190321294691610116898090215050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9723292429619640893121 : Int) * (9723292429619640893121 : Int) * (1003624400776313190321294691610116898090215050625 : Int) = (94542415671898619250948389798245790545120641 : Int) * 1001810561322006222700225 * 1001810561322006222700225 := rfl
  have hBridge15 : (q11EdgeS000G030082P07LogP1 * (q11EdgeS000G030082P07LogY ^ 2)) = N3.frac (94542415671898619250948389798245790545120641) (1003624400776313190321294691610116898090215050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1003624400776313190321294691610116898090215050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1003624400776313190321294691610116898090215050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94542415671898619250948389798245790545120641 : Int) * 1003624400776313190321294691610116898090215050625 = (94542415671898619250948389798245790545120641 : Int) * 1003624400776313190321294691610116898090215050625 := rfl
  have hBridge19 : (q11EdgeS000G030082P07LogP1 * (q11EdgeS000G030082P07LogY ^ 2)) = q11EdgeS000G030082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P07LogY ^ 2) 1 q11EdgeS000G030082P07LogP1 q11EdgeS000G030082P07LogP2 q11EdgeS000G030082P07LogP1_exact hBridge19
theorem q11EdgeS000G030082P07LogP3_exact : (q11EdgeS000G030082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G030082P07LogP3 := by
  have hBridge1 : q11EdgeS000G030082P07LogP3 = N3.frac (919263554580525139503052217329448516969353178179384240437932010561) (1005441524298180455011233378785974176438095583242357919209515822573890625) := rfl
  have hBridge2 : q11EdgeS000G030082P07LogP2 = N3.frac (94542415671898619250948389798245790545120641) (1003624400776313190321294691610116898090215050625) := rfl
  have hBridge3 : q11EdgeS000G030082P07LogY = N3.frac (-98606756511) (1000904871265) := rfl
  have hInt4 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98606756511 : Int) * (-98606756511 : Int) * (1001810561322006222700225 : Int) = (9723292429619640893121 : Int) * 1000904871265 * 1000904871265 := rfl
  have hBridge8 : (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) = N3.frac (9723292429619640893121) (1001810561322006222700225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P07LogY ^ 2) = (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) := pow_two q11EdgeS000G030082P07LogY
  have hBridge10 : (q11EdgeS000G030082P07LogY ^ 2) = N3.frac (9723292429619640893121) (1001810561322006222700225) := hBridge9.trans hBridge8
  have hInt11 : (1003624400776313190321294691610116898090215050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1005441524298180455011233378785974176438095583242357919209515822573890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94542415671898619250948389798245790545120641 : Int) * (9723292429619640893121 : Int) * (1005441524298180455011233378785974176438095583242357919209515822573890625 : Int) = (919263554580525139503052217329448516969353178179384240437932010561 : Int) * 1003624400776313190321294691610116898090215050625 * 1001810561322006222700225 := rfl
  have hBridge15 : (q11EdgeS000G030082P07LogP2 * (q11EdgeS000G030082P07LogY ^ 2)) = N3.frac (919263554580525139503052217329448516969353178179384240437932010561) (1005441524298180455011233378785974176438095583242357919209515822573890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1005441524298180455011233378785974176438095583242357919209515822573890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1005441524298180455011233378785974176438095583242357919209515822573890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (919263554580525139503052217329448516969353178179384240437932010561 : Int) * 1005441524298180455011233378785974176438095583242357919209515822573890625 = (919263554580525139503052217329448516969353178179384240437932010561 : Int) * 1005441524298180455011233378785974176438095583242357919209515822573890625 := rfl
  have hBridge19 : (q11EdgeS000G030082P07LogP2 * (q11EdgeS000G030082P07LogY ^ 2)) = q11EdgeS000G030082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P07LogY ^ 2) 2 q11EdgeS000G030082P07LogP2 q11EdgeS000G030082P07LogP3 q11EdgeS000G030082P07LogP2_exact hBridge19
theorem q11EdgeS000G030082P07LogP4_exact : (q11EdgeS000G030082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G030082P07LogP4 := by
  have hBridge1 : q11EdgeS000G030082P07LogP4 = N3.frac (8938268361078061649748058175105953757844908654967973716444813462199311737859293244250881) (1007261937833613720299252553647603925602368901824450129337201386463443321438614677859271312890625) := rfl
  have hBridge2 : q11EdgeS000G030082P07LogP3 = N3.frac (919263554580525139503052217329448516969353178179384240437932010561) (1005441524298180455011233378785974176438095583242357919209515822573890625) := rfl
  have hBridge3 : q11EdgeS000G030082P07LogY = N3.frac (-98606756511) (1000904871265) := rfl
  have hInt4 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98606756511 : Int) * (-98606756511 : Int) * (1001810561322006222700225 : Int) = (9723292429619640893121 : Int) * 1000904871265 * 1000904871265 := rfl
  have hBridge8 : (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) = N3.frac (9723292429619640893121) (1001810561322006222700225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P07LogY ^ 2) = (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) := pow_two q11EdgeS000G030082P07LogY
  have hBridge10 : (q11EdgeS000G030082P07LogY ^ 2) = N3.frac (9723292429619640893121) (1001810561322006222700225) := hBridge9.trans hBridge8
  have hInt11 : (1005441524298180455011233378785974176438095583242357919209515822573890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1007261937833613720299252553647603925602368901824450129337201386463443321438614677859271312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (919263554580525139503052217329448516969353178179384240437932010561 : Int) * (9723292429619640893121 : Int) * (1007261937833613720299252553647603925602368901824450129337201386463443321438614677859271312890625 : Int) = (8938268361078061649748058175105953757844908654967973716444813462199311737859293244250881 : Int) * 1005441524298180455011233378785974176438095583242357919209515822573890625 * 1001810561322006222700225 := rfl
  have hBridge15 : (q11EdgeS000G030082P07LogP3 * (q11EdgeS000G030082P07LogY ^ 2)) = N3.frac (8938268361078061649748058175105953757844908654967973716444813462199311737859293244250881) (1007261937833613720299252553647603925602368901824450129337201386463443321438614677859271312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1007261937833613720299252553647603925602368901824450129337201386463443321438614677859271312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1007261937833613720299252553647603925602368901824450129337201386463443321438614677859271312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8938268361078061649748058175105953757844908654967973716444813462199311737859293244250881 : Int) * 1007261937833613720299252553647603925602368901824450129337201386463443321438614677859271312890625 = (8938268361078061649748058175105953757844908654967973716444813462199311737859293244250881 : Int) * 1007261937833613720299252553647603925602368901824450129337201386463443321438614677859271312890625 := rfl
  have hBridge19 : (q11EdgeS000G030082P07LogP3 * (q11EdgeS000G030082P07LogY ^ 2)) = q11EdgeS000G030082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P07LogY ^ 2) 3 q11EdgeS000G030082P07LogP3 q11EdgeS000G030082P07LogP4 q11EdgeS000G030082P07LogP3_exact hBridge19
theorem q11EdgeS000G030082P07LogP5_exact : (q11EdgeS000G030082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G030082P07LogP5 := by
  have hBridge1 : q11EdgeS000G030082P07LogP5 = N3.frac (86909397089179071707204130846508661898735618276362217433745865600629363328363524367274070098377406501431089601) (1009085647339384297661802097750857876533972831279187650719523136798229134165519063372975390103728528831523310537587890625) := rfl
  have hBridge2 : q11EdgeS000G030082P07LogP4 = N3.frac (8938268361078061649748058175105953757844908654967973716444813462199311737859293244250881) (1007261937833613720299252553647603925602368901824450129337201386463443321438614677859271312890625) := rfl
  have hBridge3 : q11EdgeS000G030082P07LogY = N3.frac (-98606756511) (1000904871265) := rfl
  have hInt4 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98606756511 : Int) * (-98606756511 : Int) * (1001810561322006222700225 : Int) = (9723292429619640893121 : Int) * 1000904871265 * 1000904871265 := rfl
  have hBridge8 : (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) = N3.frac (9723292429619640893121) (1001810561322006222700225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P07LogY ^ 2) = (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) := pow_two q11EdgeS000G030082P07LogY
  have hBridge10 : (q11EdgeS000G030082P07LogY ^ 2) = N3.frac (9723292429619640893121) (1001810561322006222700225) := hBridge9.trans hBridge8
  have hInt11 : (1007261937833613720299252553647603925602368901824450129337201386463443321438614677859271312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1009085647339384297661802097750857876533972831279187650719523136798229134165519063372975390103728528831523310537587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8938268361078061649748058175105953757844908654967973716444813462199311737859293244250881 : Int) * (9723292429619640893121 : Int) * (1009085647339384297661802097750857876533972831279187650719523136798229134165519063372975390103728528831523310537587890625 : Int) = (86909397089179071707204130846508661898735618276362217433745865600629363328363524367274070098377406501431089601 : Int) * 1007261937833613720299252553647603925602368901824450129337201386463443321438614677859271312890625 * 1001810561322006222700225 := rfl
  have hBridge15 : (q11EdgeS000G030082P07LogP4 * (q11EdgeS000G030082P07LogY ^ 2)) = N3.frac (86909397089179071707204130846508661898735618276362217433745865600629363328363524367274070098377406501431089601) (1009085647339384297661802097750857876533972831279187650719523136798229134165519063372975390103728528831523310537587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1009085647339384297661802097750857876533972831279187650719523136798229134165519063372975390103728528831523310537587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1009085647339384297661802097750857876533972831279187650719523136798229134165519063372975390103728528831523310537587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86909397089179071707204130846508661898735618276362217433745865600629363328363524367274070098377406501431089601 : Int) * 1009085647339384297661802097750857876533972831279187650719523136798229134165519063372975390103728528831523310537587890625 = (86909397089179071707204130846508661898735618276362217433745865600629363328363524367274070098377406501431089601 : Int) * 1009085647339384297661802097750857876533972831279187650719523136798229134165519063372975390103728528831523310537587890625 := rfl
  have hBridge19 : (q11EdgeS000G030082P07LogP4 * (q11EdgeS000G030082P07LogY ^ 2)) = q11EdgeS000G030082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P07LogY ^ 2) 4 q11EdgeS000G030082P07LogP4 q11EdgeS000G030082P07LogP5 q11EdgeS000G030082P07LogP4_exact hBridge19
theorem q11EdgeS000G030082P07LogP6_exact : (q11EdgeS000G030082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G030082P07LogP6 := by
  have hBridge1 : q11EdgeS000G030082P07LogP6 = N3.frac (845045482780022122188852587894736703170487974882781940604612199118197310891082507232557760585865273039963627680098363153999815534721) (1010912658783048598315927434723184464560431873641802830638453295748032072351967947981384939535771094077032546432278341126032766399287949462890625) := rfl
  have hBridge2 : q11EdgeS000G030082P07LogP5 = N3.frac (86909397089179071707204130846508661898735618276362217433745865600629363328363524367274070098377406501431089601) (1009085647339384297661802097750857876533972831279187650719523136798229134165519063372975390103728528831523310537587890625) := rfl
  have hBridge3 : q11EdgeS000G030082P07LogY = N3.frac (-98606756511) (1000904871265) := rfl
  have hInt4 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98606756511 : Int) * (-98606756511 : Int) * (1001810561322006222700225 : Int) = (9723292429619640893121 : Int) * 1000904871265 * 1000904871265 := rfl
  have hBridge8 : (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) = N3.frac (9723292429619640893121) (1001810561322006222700225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P07LogY ^ 2) = (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) := pow_two q11EdgeS000G030082P07LogY
  have hBridge10 : (q11EdgeS000G030082P07LogY ^ 2) = N3.frac (9723292429619640893121) (1001810561322006222700225) := hBridge9.trans hBridge8
  have hInt11 : (1009085647339384297661802097750857876533972831279187650719523136798229134165519063372975390103728528831523310537587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1010912658783048598315927434723184464560431873641802830638453295748032072351967947981384939535771094077032546432278341126032766399287949462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86909397089179071707204130846508661898735618276362217433745865600629363328363524367274070098377406501431089601 : Int) * (9723292429619640893121 : Int) * (1010912658783048598315927434723184464560431873641802830638453295748032072351967947981384939535771094077032546432278341126032766399287949462890625 : Int) = (845045482780022122188852587894736703170487974882781940604612199118197310891082507232557760585865273039963627680098363153999815534721 : Int) * 1009085647339384297661802097750857876533972831279187650719523136798229134165519063372975390103728528831523310537587890625 * 1001810561322006222700225 := rfl
  have hBridge15 : (q11EdgeS000G030082P07LogP5 * (q11EdgeS000G030082P07LogY ^ 2)) = N3.frac (845045482780022122188852587894736703170487974882781940604612199118197310891082507232557760585865273039963627680098363153999815534721) (1010912658783048598315927434723184464560431873641802830638453295748032072351967947981384939535771094077032546432278341126032766399287949462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1010912658783048598315927434723184464560431873641802830638453295748032072351967947981384939535771094077032546432278341126032766399287949462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1010912658783048598315927434723184464560431873641802830638453295748032072351967947981384939535771094077032546432278341126032766399287949462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (845045482780022122188852587894736703170487974882781940604612199118197310891082507232557760585865273039963627680098363153999815534721 : Int) * 1010912658783048598315927434723184464560431873641802830638453295748032072351967947981384939535771094077032546432278341126032766399287949462890625 = (845045482780022122188852587894736703170487974882781940604612199118197310891082507232557760585865273039963627680098363153999815534721 : Int) * 1010912658783048598315927434723184464560431873641802830638453295748032072351967947981384939535771094077032546432278341126032766399287949462890625 := rfl
  have hBridge19 : (q11EdgeS000G030082P07LogP5 * (q11EdgeS000G030082P07LogY ^ 2)) = q11EdgeS000G030082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P07LogY ^ 2) 5 q11EdgeS000G030082P07LogP5 q11EdgeS000G030082P07LogP6 q11EdgeS000G030082P07LogP5_exact hBridge19
def q11EdgeS000G030082P07LogPositive : QI := ⟨((544775867041 : Rat) / 1099511627776), ((136193966761 : Rat) / 274877906944)⟩
theorem q11EdgeS000G030082P07LogPositive_exact : logPos q11EdgeS000G030082P07LogArgument q11EdgeS000G030082P07LogK = q11EdgeS000G030082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G030082P07LogArgument q11EdgeS000G030082P07LogK q11EdgeS000G030082P07LogDown q11EdgeS000G030082P07LogUp q11EdgeS000G030082P07LogY q11EdgeS000G030082P07LogH0 q11EdgeS000G030082P07LogP6 q11EdgeS000G030082P07LogPositive
    q11EdgeS000G030082P07LogDown_exact q11EdgeS000G030082P07LogUp_exact q11EdgeS000G030082P07LogY_exact q11EdgeS000G030082P07LogH0_exact q11EdgeS000G030082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P07LogDown = N3.frac (451149057377) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G030082P07LogUp = N3.frac (902298114755) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G030082P07LogY = N3.frac (-98606756511) (1000904871265) := rfl
  have hBridge7 : q11EdgeS000G030082P07LogH0 = N3.frac (77952445774325403959731697728193294902700774153990135111528014516164732423893722728476229728265105072240897777682985183132) (77699594845132590919958761526816056493115908008497449105403281533463643330744967879719105037987096720027294911394267578125) := rfl
  have hBridge8 : q11EdgeS000G030082P07LogP6 = N3.frac (845045482780022122188852587894736703170487974882781940604612199118197310891082507232557760585865273039963627680098363153999815534721) (1010912658783048598315927434723184464560431873641802830638453295748032072351967947981384939535771094077032546432278341126032766399287949462890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (451149057377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451149057376 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G030082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1000904871265 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000904871264 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-98606756511 : Int) * 1 < (0 : Int) * 1000904871265 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98606756510 rfl
  have hBridge16 : q11EdgeS000G030082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G030082P07LogY) = N3.frac (98606756511) (1000904871265) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-98606756511) (1000904871265))
  have hInt18 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (77699594845132590919958761526816056493115908008497449105403281533463643330744967879719105037987096720027294911394267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77769902975810093526597232125106659869577145263968721822924560919159979717517167892196810832407487977290023360575268971942166455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-98606756511 : Int) * (77952445774325403959731697728193294902700774153990135111528014516164732423893722728476229728265105072240897777682985183132 : Int) * (77769902975810093526597232125106659869577145263968721822924560919159979717517167892196810832407487977290023360575268971942166455078125 : Int) = (-7686637839905835963538978766772608090413432673293707272038434756550729243688355155628202150866336910316289272300027129700717868372452 : Int) * 1000904871265 * 77699594845132590919958761526816056493115908008497449105403281533463643330744967879719105037987096720027294911394267578125 := rfl
  have hBridge22 : (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogH0) = N3.frac (-7686637839905835963538978766772608090413432673293707272038434756550729243688355155628202150866336910316289272300027129700717868372452) (77769902975810093526597232125106659869577145263968721822924560919159979717517167892196810832407487977290023360575268971942166455078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (77769902975810093526597232125106659869577145263968721822924560919159979717517167892196810832407487977290023360575268971942166455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77769902975810093526597232125106659869577145263968721822924560919159979717517167892196810832407487977290023360575268971942166455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7686637839905835963538978766772608090413432673293707272038434756550729243688355155628202150866336910316289272300027129700717868372452 : Int) * (77769902975810093526597232125106659869577145263968721822924560919159979717517167892196810832407487977290023360575268971942166455078125 : Int) = (-15373275679811671927077957533545216180826865346587414544076869513101458487376710311256404301732673820632578544600054259401435736744904 : Int) * 1 * 77769902975810093526597232125106659869577145263968721822924560919159979717517167892196810832407487977290023360575268971942166455078125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogH0)) = N3.frac (-15373275679811671927077957533545216180826865346587414544076869513101458487376710311256404301732673820632578544600054259401435736744904) (77769902975810093526597232125106659869577145263968721822924560919159979717517167892196810832407487977290023360575268971942166455078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1010912658783048598315927434723184464560431873641802830638453295748032072351967947981384939535771094077032546432278341126032766399287949462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1011827404599406128861642044850690637411707019300251408922693693739399013254537644743714309522460775779680464880014688065399581193051122644820366910400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98606756511 : Int) * (845045482780022122188852587894736703170487974882781940604612199118197310891082507232557760585865273039963627680098363153999815534721 : Int) * (1011827404599406128861642044850690637411707019300251408922693693739399013254537644743714309522460775779680464880014688065399581193051122644820366910400390625 : Int) = (83327194161210084777869677493008528187987189460319962583507059242028331144291941231892219549833849686902226206947719096056113806171148913318431 : Int) * 1000904871265 * 1010912658783048598315927434723184464560431873641802830638453295748032072351967947981384939535771094077032546432278341126032766399287949462890625 := rfl
  have hBridge32 : ((-q11EdgeS000G030082P07LogY) * q11EdgeS000G030082P07LogP6) = N3.frac (83327194161210084777869677493008528187987189460319962583507059242028331144291941231892219549833849686902226206947719096056113806171148913318431) (1011827404599406128861642044850690637411707019300251408922693693739399013254537644743714309522460775779680464880014688065399581193051122644820366910400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1000904871265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-98606756511 : Int) * (-98606756511 : Int) * (1001810561322006222700225 : Int) = (9723292429619640893121 : Int) * 1000904871265 * 1000904871265 := rfl
  have hBridge37 : (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) = N3.frac (9723292429619640893121) (1001810561322006222700225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G030082P07LogY ^ 2) = (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogY) := pow_two q11EdgeS000G030082P07LogY
  have hBridge39 : (q11EdgeS000G030082P07LogY ^ 2) = N3.frac (9723292429619640893121) (1001810561322006222700225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1001810561322006222700225 - (9723292429619640893121 : Int) * 1) * (1001810561322006222700225 : Int) = (992087268892386581807104 : Int) * 1 * 1001810561322006222700225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G030082P07LogY ^ 2)) = N3.frac (992087268892386581807104) (1001810561322006222700225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1011827404599406128861642044850690637411707019300251408922693693739399013254537644743714309522460775779680464880014688065399581193051122644820366910400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1001810561322006222700225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1002006891497367839710125041483603463175221496865114392934880387298947282216001497993623897546537863408207822394560523004102000751432448035363225600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (992087268892386581807104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (83327194161210084777869677493008528187987189460319962583507059242028331144291941231892219549833849686902226206947719096056113806171148913318431 : Int) * 1001810561322006222700225 * (1002006891497367839710125041483603463175221496865114392934880387298947282216001497993623897546537863408207822394560523004102000751432448035363225600000000000 : Int) = (83327194161210084777869677493008528187987189460319962583507059242028331144291941231892219549833849686902226206947719096056113806171148913318431 : Int) * 1011827404599406128861642044850690637411707019300251408922693693739399013254537644743714309522460775779680464880014688065399581193051122644820366910400390625 * (992087268892386581807104 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G030082P07LogY) * q11EdgeS000G030082P07LogP6) / ((1 : Rat) - (q11EdgeS000G030082P07LogY ^ 2))) = N3.frac (83327194161210084777869677493008528187987189460319962583507059242028331144291941231892219549833849686902226206947719096056113806171148913318431) (1002006891497367839710125041483603463175221496865114392934880387298947282216001497993623897546537863408207822394560523004102000751432448035363225600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1002006891497367839710125041483603463175221496865114392934880387298947282216001497993623897546537863408207822394560523004102000751432448035363225600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (501003445748683919855062520741801731587610748432557196467440193649473641108000748996811948773268931704103911197280261502051000375716224017681612800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (83327194161210084777869677493008528187987189460319962583507059242028331144291941231892219549833849686902226206947719096056113806171148913318431 : Int) * (501003445748683919855062520741801731587610748432557196467440193649473641108000748996811948773268931704103911197280261502051000375716224017681612800000000000 : Int) = (83327194161210084777869677493008528187987189460319962583507059242028331144291941231892219549833849686902226206947719096056113806171148913318431 : Int) * 1 * 1002006891497367839710125041483603463175221496865114392934880387298947282216001497993623897546537863408207822394560523004102000751432448035363225600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G030082P07LogY) * q11EdgeS000G030082P07LogP6) / ((1 : Rat) - (q11EdgeS000G030082P07LogY ^ 2)))) = N3.frac (83327194161210084777869677493008528187987189460319962583507059242028331144291941231892219549833849686902226206947719096056113806171148913318431) (501003445748683919855062520741801731587610748432557196467440193649473641108000748996811948773268931704103911197280261502051000375716224017681612800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G030082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G030082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G030082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G030082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((902298114755 : Int) * 549755813888 - (451149057377 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G030082P07LogUp - q11EdgeS000G030082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902298114754 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (451149057377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (902298114754 : Int) = (1 : Int) * 1099511627776 * (451149057377 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G030082P07LogUp - q11EdgeS000G030082P07LogDown) / q11EdgeS000G030082P07LogDown) = N3.frac (1) (902298114754) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (77769902975810093526597232125106659869577145263968721822924560919159979717517167892196810832407487977290023360575268971942166455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (501003445748683919855062520741801731587610748432557196467440193649473641108000748996811948773268931704103911197280261502051000375716224017681612800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7715453064529732365767962819423746666449205525861380825598578982201894073063211534550904011108341548243200232438116027131585405786029849872296837120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15373275679811671927077957533545216180826865346587414544076869513101458487376710311256404301732673820632578544600054259401435736744904 : Int) * 501003445748683919855062520741801731587610748432557196467440193649473641108000748996811948773268931704103911197280261502051000375716224017681612800000000000 - (83327194161210084777869677493008528187987189460319962583507059242028331144291941231892219549833849686902226206947719096056113806171148913318431 : Int) * 77769902975810093526597232125106659869577145263968721822924560919159979717517167892196810832407487977290023360575268971942166455078125) * (7715453064529732365767962819423746666449205525861380825598578982201894073063211534550904011108341548243200232438116027131585405786029849872296837120000000000 : Int) = (-1525163108312694167963331339470818330849577824970917352539218554279369625884260831968379047484436828709037339728762892165463875070822820039335969553563403639 : Int) * 77769902975810093526597232125106659869577145263968721822924560919159979717517167892196810832407487977290023360575268971942166455078125 * 501003445748683919855062520741801731587610748432557196467440193649473641108000748996811948773268931704103911197280261502051000375716224017681612800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082P07LogY) * q11EdgeS000G030082P07LogP6) / ((1 : Rat) - (q11EdgeS000G030082P07LogY ^ 2))))) = N3.frac (-1525163108312694167963331339470818330849577824970917352539218554279369625884260831968379047484436828709037339728762892165463875070822820039335969553563403639) (7715453064529732365767962819423746666449205525861380825598578982201894073063211534550904011108341548243200232438116027131585405786029849872296837120000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G030082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7715453064529732365767962819423746666449205525861380825598578982201894073063211534550904011108341548243200232438116027131585405786029849872296837120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (376731106666490838172263809542175130197715113567450235624930614365326859036289625710493359917399489660312511349517384137284443641895988763295744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1525163108312694167963331339470818330849577824970917352539218554279369625884260831968379047484436828709037339728762892165463875070822820039335969553563403639 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 7715453064529732365767962819423746666449205525861380825598578982201894073063211534550904011108341548243200232438116027131585405786029849872296837120000000000) * (376731106666490838172263809542175130197715113567450235624930614365326859036289625710493359917399489660312511349517384137284443641895988763295744000000000000000000000 : Int) = (186659249517025371144233519546081164833108941567511646412245378959072786325330601447943897557608795047348514106534049974240490087678799356059078593839122478448674373 : Int) * 7715453064529732365767962819423746666449205525861380825598578982201894073063211534550904011108341548243200232438116027131585405786029849872296837120000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082P07LogY) * q11EdgeS000G030082P07LogP6) / ((1 : Rat) - (q11EdgeS000G030082P07LogY ^ 2))))) + ((q11EdgeS000G030082P07LogK : Rat) * L2.lo)) = N3.frac (186659249517025371144233519546081164833108941567511646412245378959072786325330601447943897557608795047348514106534049974240490087678799356059078593839122478448674373) (376731106666490838172263809542175130197715113567450235624930614365326859036289625710493359917399489660312511349517384137284443641895988763295744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (77769902975810093526597232125106659869577145263968721822924560919159979717517167892196810832407487977290023360575268971942166455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (501003445748683919855062520741801731587610748432557196467440193649473641108000748996811948773268931704103911197280261502051000375716224017681612800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (38577265322648661828839814097118733332246027629306904127992894911009470365316057672754520055541707741216001162190580135657927028930149249361484185600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15373275679811671927077957533545216180826865346587414544076869513101458487376710311256404301732673820632578544600054259401435736744904 : Int) * 501003445748683919855062520741801731587610748432557196467440193649473641108000748996811948773268931704103911197280261502051000375716224017681612800000000000 + (83327194161210084777869677493008528187987189460319962583507059242028331144291941231892219549833849686902226206947719096056113806171148913318431 : Int) * 77769902975810093526597232125106659869577145263968721822924560919159979717517167892196810832407487977290023360575268971942166455078125) * (38577265322648661828839814097118733332246027629306904127992894911009470365316057672754520055541707741216001162190580135657927028930149249361484185600000000000 : Int) = (-7625815541550638451915830344298299723913965811513636735519203497158988042298031796845674278472472741734512285792031517991449426613321458670529490835165979821 : Int) * 77769902975810093526597232125106659869577145263968721822924560919159979717517167892196810832407487977290023360575268971942166455078125 * 501003445748683919855062520741801731587610748432557196467440193649473641108000748996811948773268931704103911197280261502051000375716224017681612800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P07LogY) * q11EdgeS000G030082P07LogP6) / ((1 : Rat) - (q11EdgeS000G030082P07LogY ^ 2))))) = N3.frac (-7625815541550638451915830344298299723913965811513636735519203497158988042298031796845674278472472741734512285792031517991449426613321458670529490835165979821) (38577265322648661828839814097118733332246027629306904127992894911009470365316057672754520055541707741216001162190580135657927028930149249361484185600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (38577265322648661828839814097118733332246027629306904127992894911009470365316057672754520055541707741216001162190580135657927028930149249361484185600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902298114754 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (38577265322648661828839814097118733332246027629306904127992894911009470365316057672754520055541707741216001162190580135657927028930149249361484185600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7625815541550638451915830344298299723913965811513636735519203497158988042298031796845674278472472741734512285792031517991449426613321458670529490835165979821 : Int) * 902298114754 + (1 : Int) * 38577265322648661828839814097118733332246027629306904127992894911009470365316057672754520055541707741216001162190580135657927028930149249361484185600000000000) * (38577265322648661828839814097118733332246027629306904127992894911009470365316057672754520055541707741216001162190580135657927028930149249361484185600000000000 : Int) = (-7625815541507883995609373073155459862391859739878228164094206767892251083293493964822793055507285342551064132472610866338233836727766879914952044435165979821 : Int) * 38577265322648661828839814097118733332246027629306904127992894911009470365316057672754520055541707741216001162190580135657927028930149249361484185600000000000 * 902298114754 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P07LogY) * q11EdgeS000G030082P07LogP6) / ((1 : Rat) - (q11EdgeS000G030082P07LogY ^ 2))))) + ((q11EdgeS000G030082P07LogUp - q11EdgeS000G030082P07LogDown) / q11EdgeS000G030082P07LogDown)) = N3.frac (-7625815541507883995609373073155459862391859739878228164094206767892251083293493964822793055507285342551064132472610866338233836727766879914952044435165979821) (38577265322648661828839814097118733332246027629306904127992894911009470365316057672754520055541707741216001162190580135657927028930149249361484185600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G030082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (38577265322648661828839814097118733332246027629306904127992894911009470365316057672754520055541707741216001162190580135657927028930149249361484185600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (376731106666490838172263809542175130197715113567450235624930614365326859036289625710493359917399489660312511349517384137284443641895988763295744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7625815541507883995609373073155459862391859739878228164094206767892251083293493964822793055507285342551064132472610866338233836727766879914952044435165979821 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 38577265322648661828839814097118733332246027629306904127992894911009470365316057672754520055541707741216001162190580135657927028930149249361484185600000000000) * (376731106666490838172263809542175130197715113567450235624930614365326859036289625710493359917399489660312511349517384137284443641895988763295744000000000000000000000 : Int) = (186659249517568211420072004795312419263625242339713573481914637075614817089547428498042644161907768276517235651717109566333278562176238813260111116901438763833063867 : Int) * 38577265322648661828839814097118733332246027629306904127992894911009470365316057672754520055541707741216001162190580135657927028930149249361484185600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P07LogY) * q11EdgeS000G030082P07LogP6) / ((1 : Rat) - (q11EdgeS000G030082P07LogY ^ 2))))) + ((q11EdgeS000G030082P07LogUp - q11EdgeS000G030082P07LogDown) / q11EdgeS000G030082P07LogDown)) + ((q11EdgeS000G030082P07LogK : Rat) * L2.hi)) = N3.frac (186659249517568211420072004795312419263625242339713573481914637075614817089547428498042644161907768276517235651717109566333278562176238813260111116901438763833063867) (376731106666490838172263809542175130197715113567450235624930614365326859036289625710493359917399489660312511349517384137284443641895988763295744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (376731106666490838172263809542175130197715113567450235624930614365326859036289625710493359917399489660312511349517384137284443641895988763295744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544775867041 : Int) * 376731106666490838172263809542175130197715113567450235624930614365326859036289625710493359917399489660312511349517384137284443641895988763295744000000000000000000000 ≤ (186659249517025371144233519546081164833108941567511646412245378959072786325330601447943897557608795047348514106534049974240490087678799356059078593839122478448674373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 358106066108900190849068376938466970817714596374345042088350217368216569346511531017653855056468800596665624455499565336522649761385858829597217350533439126606184448 rfl
  have hInt115 : (186659249517025371144233519546081164833108941567511646412245378959072786325330601447943897557608795047348514106534049974240490087678799356059078593839122478448674373 : Int) * 1099511627776 < ((544775867041 : Int)+1) * 376731106666490838172263809542175130197715113567450235624930614365326859036289625710493359917399489660312511349517384137284443641895988763295744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18625040557590647323195432603708159380000517193105193536580396997110289689778094692839504860930689063646886894017818800761793880510129933698526649466560873393815551 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082P07LogY) * q11EdgeS000G030082P07LogP6) / ((1 : Rat) - (q11EdgeS000G030082P07LogY ^ 2))))) + ((q11EdgeS000G030082P07LogK : Rat) * L2.lo))) = N3.frac (544775867041) 1099511627776 := root129_rdn_cert (544775867041 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (376731106666490838172263809542175130197715113567450235624930614365326859036289625710493359917399489660312511349517384137284443641895988763295744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544775867044 : Int)-1) * 376731106666490838172263809542175130197715113567450235624930614365326859036289625710493359917399489660312511349517384137284443641895988763295744000000000000000000000 < (186659249517568211420072004795312419263625242339713573481914637075614817089547428498042644161907768276517235651717109566333278562176238813260111116901438763833063867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201503048085464274152962369405506460568030973375528320503917146522275614937873460026783749790417930765148385758417231087485283608711035603169368578477289534539169791 rfl
  have hInt119 : (186659249517568211420072004795312419263625242339713573481914637075614817089547428498042644161907768276517235651717109566333278562176238813260111116901438763833063867 : Int) * 1099511627776 ≤ (544775867044 : Int) * 376731106666490838172263809542175130197715113567450235624930614365326859036289625710493359917399489660312511349517384137284443641895988763295744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175228058581026564019301440136668669629684140191921915121013467843051244098416165683709610126981558895164125591100153049799160033184953160126375421522710465460830208 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P07LogY) * q11EdgeS000G030082P07LogP6) / ((1 : Rat) - (q11EdgeS000G030082P07LogY ^ 2))))) + ((q11EdgeS000G030082P07LogUp - q11EdgeS000G030082P07LogDown) / q11EdgeS000G030082P07LogDown)) + ((q11EdgeS000G030082P07LogK : Rat) * L2.hi))) = N3.frac (544775867044) 1099511627776 := root129_rup_cert (544775867044 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G030082P07LogPositive.lo = N3.frac (544775867041) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G030082P07LogPositive.hi = N3.frac (136193966761) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544775867041 : Int) * 1099511627776 = (544775867041 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G030082P07LogY) * q11EdgeS000G030082P07LogP6) / ((1 : Rat) - (q11EdgeS000G030082P07LogY ^ 2))))) + ((q11EdgeS000G030082P07LogK : Rat) * L2.lo))) = q11EdgeS000G030082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544775867044 : Int) * 274877906944 = (136193966761 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G030082P07LogY * q11EdgeS000G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G030082P07LogY) * q11EdgeS000G030082P07LogP6) / ((1 : Rat) - (q11EdgeS000G030082P07LogY ^ 2))))) + ((q11EdgeS000G030082P07LogUp - q11EdgeS000G030082P07LogDown) / q11EdgeS000G030082P07LogDown)) + ((q11EdgeS000G030082P07LogK : Rat) * L2.hi))) = q11EdgeS000G030082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G030082P07LogValue : QI := ⟨((544775867041 : Rat) / 1099511627776), ((136193966761 : Rat) / 274877906944)⟩
theorem q11EdgeS000G030082P07LogValue_exact : logI q11EdgeS000G030082P07LogArgument = q11EdgeS000G030082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G030082P07LogArgument q11EdgeS000G030082P07LogK q11EdgeS000G030082P07LogPositive q11EdgeS000G030082P07LogValue q11EdgeS000G030082P07LogK_exact q11EdgeS000G030082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P07LogArgument = N3.frac (1643068201956643757741152969435962809) (1001095183365315464316575436094140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1001095183365315464316575436094140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001095183365315464316575436094140624 rfl
  have hInt7 : (0 : Int) * 1001095183365315464316575436094140625 < (1643068201956643757741152969435962809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1643068201956643757741152969435962808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G030082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082P07LogPositive.lo = N3.frac (544775867041) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G030082P07LogPositive.hi = N3.frac (136193966761) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G030082P07LogValue.lo = N3.frac (544775867041) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G030082P07LogValue.hi = N3.frac (136193966761) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (544775867041 : Int) * 1099511627776 = (544775867041 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G030082P07LogPositive.lo = q11EdgeS000G030082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (136193966761 : Int) * 274877906944 = (136193966761 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G030082P07LogPositive.hi = q11EdgeS000G030082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G030082P07AtanMagnitude : Rat := ((1280701902170253803 : Rat) / 53580217750000000)
def q11EdgeS000G030082P07AtanReduced : Rat := ((53580217750000000 : Rat) / 1280701902170253803)
def q11EdgeS000G030082P07AtanRatio : Rat := ((53580217750000000 : Rat) / 1280701902170253803)
def q11EdgeS000G030082P07AtanDown : Rat := ((5749979009 : Rat) / 137438953472)
def q11EdgeS000G030082P07AtanUp : Rat := ((45999832073 : Rat) / 1099511627776)
def q11EdgeS000G030082P07AtanIndex : Nat := 0
theorem q11EdgeS000G030082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G030082P07AtanArgument = q11EdgeS000G030082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G030082P07AtanArgument = N3.frac (1280701902170253803) (53580217750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53580217750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53580217749999999 rfl
  have hInt5 : (0 : Int) * 53580217750000000 ≤ (1280701902170253803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1280701902170253803 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G030082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G030082P07AtanMagnitude = N3.frac (1280701902170253803) (53580217750000000) := rfl
  have hInt8 : (53580217750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53580217750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1280701902170253803 : Int) * 53580217750000000 = (1280701902170253803 : Int) * 53580217750000000 := rfl
  have hBridge11 : q11EdgeS000G030082P07AtanArgument = q11EdgeS000G030082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G030082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G030082P07AtanMagnitude = q11EdgeS000G030082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G030082P07AtanMagnitude = N3.frac (1280701902170253803) (53580217750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53580217750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53580217749999999 rfl
  have hInt5 : (1 : Int) * 53580217750000000 < (1280701902170253803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1227121684420253802 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G030082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (53580217750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1280701902170253803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1280701902170253803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 53580217750000000 * (1280701902170253803 : Int) = (53580217750000000 : Int) * 1 * (1280701902170253803 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G030082P07AtanMagnitude) = N3.frac (53580217750000000) (1280701902170253803) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G030082P07AtanReduced = N3.frac (53580217750000000) (1280701902170253803) := rfl
  have hInt14 : (1280701902170253803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1280701902170253803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (53580217750000000 : Int) * 1280701902170253803 = (53580217750000000 : Int) * 1280701902170253803 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G030082P07AtanMagnitude) = q11EdgeS000G030082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G030082P07AtanIndex_exact : atIdx q11EdgeS000G030082P07AtanReduced = q11EdgeS000G030082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G030082P07AtanReduced = N3.frac (53580217750000000) (1280701902170253803) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1280701902170253803 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1280701902170253802 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (53580217750000000 : Int) * 8 < (1 : Int) * 1280701902170253803 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 852060160170253802 rfl
  have hBridge13 : q11EdgeS000G030082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G030082P07AtanIndex]
theorem q11EdgeS000G030082P07AtanRatio_exact : (q11EdgeS000G030082P07AtanReduced - (q11EdgeS000G030082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G030082P07AtanReduced * ((q11EdgeS000G030082P07AtanIndex : Rat) / 4)) = q11EdgeS000G030082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G030082P07AtanReduced = N3.frac (53580217750000000) (1280701902170253803) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G030082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G030082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G030082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G030082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1280701902170253803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1280701902170253803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((53580217750000000 : Int) * 1 - (0 : Int) * 1280701902170253803) * (1280701902170253803 : Int) = (53580217750000000 : Int) * 1280701902170253803 * 1 := rfl
  have hBridge16 : (q11EdgeS000G030082P07AtanReduced - ((q11EdgeS000G030082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (53580217750000000) (1280701902170253803) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1280701902170253803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53580217750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1280701902170253803 * 1 := rfl
  have hBridge22 : (q11EdgeS000G030082P07AtanReduced * ((q11EdgeS000G030082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G030082P07AtanReduced * ((q11EdgeS000G030082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1280701902170253803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1280701902170253803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (53580217750000000 : Int) * 1 * (1280701902170253803 : Int) = (53580217750000000 : Int) * 1280701902170253803 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082P07AtanReduced - ((q11EdgeS000G030082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082P07AtanReduced * ((q11EdgeS000G030082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (53580217750000000) (1280701902170253803) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G030082P07AtanRatio = N3.frac (53580217750000000) (1280701902170253803) := rfl
  have hInt35 : (1280701902170253803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1280701902170253803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (53580217750000000 : Int) * 1280701902170253803 = (53580217750000000 : Int) * 1280701902170253803 := rfl
  have hBridge38 : ((q11EdgeS000G030082P07AtanReduced - ((q11EdgeS000G030082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G030082P07AtanReduced * ((q11EdgeS000G030082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G030082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G030082P07AtanDown_exact : rdn q11EdgeS000G030082P07AtanRatio = q11EdgeS000G030082P07AtanDown := by
  have hBridge1 : q11EdgeS000G030082P07AtanRatio = N3.frac (53580217750000000) (1280701902170253803) := rfl
  have hInt2 : 0 < (1280701902170253803 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (45999832072 : Int) * 1280701902170253803 ≤ (53580217750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 772380932380630184 rfl
  have hInt4 : (53580217750000000 : Int) * 1099511627776 < ((45999832072 : Int)+1) * 1280701902170253803 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 508320969789623618 rfl
  have hBridge5 : (rdn q11EdgeS000G030082P07AtanRatio) = N3.frac (45999832072) 1099511627776 := root129_rdn_cert (45999832072 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082P07AtanDown = N3.frac (5749979009) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45999832072 : Int) * 137438953472 = (5749979009 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G030082P07AtanRatio) = q11EdgeS000G030082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G030082P07AtanUp_exact : rup q11EdgeS000G030082P07AtanRatio = q11EdgeS000G030082P07AtanUp := by
  have hBridge1 : q11EdgeS000G030082P07AtanRatio = N3.frac (53580217750000000) (1280701902170253803) := rfl
  have hInt2 : 0 < (1280701902170253803 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((45999832073 : Int)-1) * 1280701902170253803 < (53580217750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 772380932380630183 rfl
  have hInt4 : (53580217750000000 : Int) * 1099511627776 ≤ (45999832073 : Int) * 1280701902170253803 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 508320969789623619 rfl
  have hBridge5 : (rup q11EdgeS000G030082P07AtanRatio) = N3.frac (45999832073) 1099511627776 := root129_rup_cert (45999832073 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G030082P07AtanUp = N3.frac (45999832073) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45999832073 : Int) * 1099511627776 = (45999832073 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G030082P07AtanRatio) = q11EdgeS000G030082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G030082P07AtanH0 : Rat := ((8328148193167582079583101697446648543602256716566479733632902831049966851324013498349761367795709384754033349121477 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS000G030082P07AtanH1 : Rat := ((146894299793637551546400855338751737439374584546192646656806876280989442778422108514278397243 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS000G030082P07AtanH2 : Rat := ((4664979179304461859759192999411696581795769089024964727755271263092677 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G030082P07AtanH3 : Rat := ((35276360573209179604002219398025653959417340479 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G030082P07AtanH4 : Rat := ((207486564918828923803895 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G030082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G030082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G030082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G030082P07AtanP1 : Rat := ((33062258603940622081 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G030082P07AtanP2 : Rat := ((1093112943993845692589312795585264770561 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G030082P07AtanP3 : Rat := ((36140782837639388101013027908253146260656582747704075357441 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G030082P07AtanP4 : Rat := ((1194895908326892429816083261337863192177382534889356607275208107649819972254721 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G030082P07AtanP5 : Rat := ((39505957525894244049811199300528815299752595736086770623120323362446916479005516371192360929094401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G030082P07AtanP6 : Rat := ((1306156184117409741583956139823711684036812440794733874975177246774291556763400338358427338115382959449809671914068481 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G030082P07AtanH6_exact : hsum (-q11EdgeS000G030082P07AtanDown ^ 2) 6 0 = q11EdgeS000G030082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G030082P07AtanDown = N3.frac (5749979009) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5749979009 : Int) * (5749979009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33062258603940622081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P07AtanDown ^ 2) = (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) := pow_two q11EdgeS000G030082P07AtanDown
  have hBridge8 : (q11EdgeS000G030082P07AtanDown ^ 2) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P07AtanDown ^ 2)) = N3.frac (-33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G030082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G030082P07AtanH5_exact : hsum (-q11EdgeS000G030082P07AtanDown ^ 2) 5 1 = q11EdgeS000G030082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G030082P07AtanDown = N3.frac (5749979009) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5749979009 : Int) * (5749979009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33062258603940622081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P07AtanDown ^ 2) = (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) := pow_two q11EdgeS000G030082P07AtanDown
  have hBridge8 : (q11EdgeS000G030082P07AtanDown ^ 2) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P07AtanDown ^ 2)) = N3.frac (-33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-33062258603940622081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P07AtanDown ^ 2)) * q11EdgeS000G030082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082P07AtanDown ^ 2)) * q11EdgeS000G030082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G030082P07AtanDown ^ 2)) * q11EdgeS000G030082P07AtanH6)) = q11EdgeS000G030082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P07AtanDown ^ 2) 5 0 q11EdgeS000G030082P07AtanH6 q11EdgeS000G030082P07AtanH5 q11EdgeS000G030082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_29523fa14c7d4e2b : q11EdgeS000G030082P07AtanH4 = N3.frac (207486564918828923803895) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G030082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P07AtanH4_exact : hsum (-q11EdgeS000G030082P07AtanDown ^ 2) 4 2 = q11EdgeS000G030082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G030082P07AtanDown = N3.frac (5749979009) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5749979009 : Int) * (5749979009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33062258603940622081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P07AtanDown ^ 2) = (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) := pow_two q11EdgeS000G030082P07AtanDown
  have hBridge8 : (q11EdgeS000G030082P07AtanDown ^ 2) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P07AtanDown ^ 2)) = N3.frac (-33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P07AtanH4 = N3.frac (207486564918828923803895) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_29523fa14c7d4e2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-33062258603940622081 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-33062258603940622081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P07AtanDown ^ 2)) * q11EdgeS000G030082P07AtanH5) = N3.frac (-33062258603940622081) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-33062258603940622081 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207486564918828923803895 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082P07AtanDown ^ 2)) * q11EdgeS000G030082P07AtanH5)) = N3.frac (207486564918828923803895) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207486564918828923803895 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207486564918828923803895 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G030082P07AtanDown ^ 2)) * q11EdgeS000G030082P07AtanH5)) = q11EdgeS000G030082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P07AtanDown ^ 2) 4 1 q11EdgeS000G030082P07AtanH5 q11EdgeS000G030082P07AtanH4 q11EdgeS000G030082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e7611675af2f49dd : q11EdgeS000G030082P07AtanH3 = N3.frac (35276360573209179604002219398025653959417340479) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G030082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P07AtanH3_exact : hsum (-q11EdgeS000G030082P07AtanDown ^ 2) 3 3 = q11EdgeS000G030082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G030082P07AtanDown = N3.frac (5749979009) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5749979009 : Int) * (5749979009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33062258603940622081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P07AtanDown ^ 2) = (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) := pow_two q11EdgeS000G030082P07AtanDown
  have hBridge8 : (q11EdgeS000G030082P07AtanDown ^ 2) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P07AtanDown ^ 2)) = N3.frac (-33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P07AtanH3 = N3.frac (35276360573209179604002219398025653959417340479) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e7611675af2f49dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P07AtanH4 = N3.frac (207486564918828923803895) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_29523fa14c7d4e2b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-33062258603940622081 : Int) * (207486564918828923803895 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-6859974466189636027194049407050095150805495 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P07AtanDown ^ 2)) * q11EdgeS000G030082P07AtanH4) = N3.frac (-6859974466189636027194049407050095150805495) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-6859974466189636027194049407050095150805495 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35276360573209179604002219398025653959417340479 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082P07AtanDown ^ 2)) * q11EdgeS000G030082P07AtanH4)) = N3.frac (35276360573209179604002219398025653959417340479) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35276360573209179604002219398025653959417340479 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35276360573209179604002219398025653959417340479 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G030082P07AtanDown ^ 2)) * q11EdgeS000G030082P07AtanH4)) = q11EdgeS000G030082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P07AtanDown ^ 2) 3 2 q11EdgeS000G030082P07AtanH4 q11EdgeS000G030082P07AtanH3 q11EdgeS000G030082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2f8643509fd4c68e : q11EdgeS000G030082P07AtanH2 = N3.frac (4664979179304461859759192999411696581795769089024964727755271263092677) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G030082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P07AtanH2_exact : hsum (-q11EdgeS000G030082P07AtanDown ^ 2) 2 4 = q11EdgeS000G030082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G030082P07AtanDown = N3.frac (5749979009) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5749979009 : Int) * (5749979009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33062258603940622081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P07AtanDown ^ 2) = (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) := pow_two q11EdgeS000G030082P07AtanDown
  have hBridge8 : (q11EdgeS000G030082P07AtanDown ^ 2) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P07AtanDown ^ 2)) = N3.frac (-33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P07AtanH2 = N3.frac (4664979179304461859759192999411696581795769089024964727755271263092677) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2f8643509fd4c68e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P07AtanH3 = N3.frac (35276360573209179604002219398025653959417340479) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e7611675af2f49dd
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-33062258603940622081 : Int) * (35276360573209179604002219398025653959417340479 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1166316155877296933373472882890886482373236436037890919185842516799 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P07AtanDown ^ 2)) * q11EdgeS000G030082P07AtanH3) = N3.frac (-1166316155877296933373472882890886482373236436037890919185842516799) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1166316155877296933373472882890886482373236436037890919185842516799 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4664979179304461859759192999411696581795769089024964727755271263092677 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082P07AtanDown ^ 2)) * q11EdgeS000G030082P07AtanH3)) = N3.frac (4664979179304461859759192999411696581795769089024964727755271263092677) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4664979179304461859759192999411696581795769089024964727755271263092677 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4664979179304461859759192999411696581795769089024964727755271263092677 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G030082P07AtanDown ^ 2)) * q11EdgeS000G030082P07AtanH3)) = q11EdgeS000G030082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P07AtanDown ^ 2) 2 3 q11EdgeS000G030082P07AtanH3 q11EdgeS000G030082P07AtanH2 q11EdgeS000G030082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c4c49337a7102f6f : q11EdgeS000G030082P07AtanH1 = N3.frac (146894299793637551546400855338751737439374584546192646656806876280989442778422108514278397243) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G030082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P07AtanH1_exact : hsum (-q11EdgeS000G030082P07AtanDown ^ 2) 1 5 = q11EdgeS000G030082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G030082P07AtanDown = N3.frac (5749979009) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5749979009 : Int) * (5749979009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33062258603940622081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P07AtanDown ^ 2) = (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) := pow_two q11EdgeS000G030082P07AtanDown
  have hBridge8 : (q11EdgeS000G030082P07AtanDown ^ 2) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P07AtanDown ^ 2)) = N3.frac (-33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P07AtanH1 = N3.frac (146894299793637551546400855338751737439374584546192646656806876280989442778422108514278397243) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c4c49337a7102f6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P07AtanH2 = N3.frac (4664979179304461859759192999411696581795769089024964727755271263092677) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2f8643509fd4c68e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-33062258603940622081 : Int) * (4664979179304461859759192999411696581795769089024964727755271263092677 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-154234748008162806102567793300248561528290121567126435989512406779957298243759963335600837 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P07AtanDown ^ 2)) * q11EdgeS000G030082P07AtanH2) = N3.frac (-154234748008162806102567793300248561528290121567126435989512406779957298243759963335600837) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-154234748008162806102567793300248561528290121567126435989512406779957298243759963335600837 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146894299793637551546400855338751737439374584546192646656806876280989442778422108514278397243 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082P07AtanDown ^ 2)) * q11EdgeS000G030082P07AtanH2)) = N3.frac (146894299793637551546400855338751737439374584546192646656806876280989442778422108514278397243) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146894299793637551546400855338751737439374584546192646656806876280989442778422108514278397243 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146894299793637551546400855338751737439374584546192646656806876280989442778422108514278397243 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G030082P07AtanDown ^ 2)) * q11EdgeS000G030082P07AtanH2)) = q11EdgeS000G030082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P07AtanDown ^ 2) 1 4 q11EdgeS000G030082P07AtanH2 q11EdgeS000G030082P07AtanH1 q11EdgeS000G030082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3ac9c169ce2a0dee : q11EdgeS000G030082P07AtanH0 = N3.frac (8328148193167582079583101697446648543602256716566479733632902831049966851324013498349761367795709384754033349121477) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G030082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P07AtanH0_exact : hsum (-q11EdgeS000G030082P07AtanDown ^ 2) 0 6 = q11EdgeS000G030082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G030082P07AtanDown = N3.frac (5749979009) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5749979009 : Int) * (5749979009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33062258603940622081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G030082P07AtanDown ^ 2) = (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) := pow_two q11EdgeS000G030082P07AtanDown
  have hBridge8 : (q11EdgeS000G030082P07AtanDown ^ 2) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G030082P07AtanDown ^ 2)) = N3.frac (-33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G030082P07AtanH0 = N3.frac (8328148193167582079583101697446648543602256716566479733632902831049966851324013498349761367795709384754033349121477) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3ac9c169ce2a0dee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G030082P07AtanH1 = N3.frac (146894299793637551546400855338751737439374584546192646656806876280989442778422108514278397243) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c4c49337a7102f6f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-33062258603940622081 : Int) * (146894299793637551546400855338751737439374584546192646656806876280989442778422108514278397243 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-4856657327222026285237776857405523451045076168064498815878702501755923226635596410396870313191536595757055322683 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G030082P07AtanDown ^ 2)) * q11EdgeS000G030082P07AtanH1) = N3.frac (-4856657327222026285237776857405523451045076168064498815878702501755923226635596410396870313191536595757055322683) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-4856657327222026285237776857405523451045076168064498815878702501755923226635596410396870313191536595757055322683 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8328148193167582079583101697446648543602256716566479733632902831049966851324013498349761367795709384754033349121477 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082P07AtanDown ^ 2)) * q11EdgeS000G030082P07AtanH1)) = N3.frac (8328148193167582079583101697446648543602256716566479733632902831049966851324013498349761367795709384754033349121477) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8328148193167582079583101697446648543602256716566479733632902831049966851324013498349761367795709384754033349121477 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8328148193167582079583101697446648543602256716566479733632902831049966851324013498349761367795709384754033349121477 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G030082P07AtanDown ^ 2)) * q11EdgeS000G030082P07AtanH1)) = q11EdgeS000G030082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G030082P07AtanDown ^ 2) 0 5 q11EdgeS000G030082P07AtanH1 q11EdgeS000G030082P07AtanH0 q11EdgeS000G030082P07AtanH1_exact hBridge33
theorem q11EdgeS000G030082P07AtanP0_exact : (q11EdgeS000G030082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G030082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G030082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G030082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6e2bf34e88b3c60b : q11EdgeS000G030082P07AtanP1 = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G030082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P07AtanP1_exact : (q11EdgeS000G030082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G030082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G030082P07AtanP1 = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6e2bf34e88b3c60b
  have hBridge2 : q11EdgeS000G030082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G030082P07AtanDown = N3.frac (5749979009) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5749979009 : Int) * (5749979009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33062258603940622081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P07AtanDown ^ 2) = (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) := pow_two q11EdgeS000G030082P07AtanDown
  have hBridge10 : (q11EdgeS000G030082P07AtanDown ^ 2) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (33062258603940622081 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33062258603940622081 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P07AtanP0 * (q11EdgeS000G030082P07AtanDown ^ 2)) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33062258603940622081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (33062258603940622081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P07AtanP0 * (q11EdgeS000G030082P07AtanDown ^ 2)) = q11EdgeS000G030082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P07AtanDown ^ 2) 0 q11EdgeS000G030082P07AtanP0 q11EdgeS000G030082P07AtanP1 q11EdgeS000G030082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_410bf38895272820 : q11EdgeS000G030082P07AtanP2 = N3.frac (1093112943993845692589312795585264770561) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G030082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P07AtanP2_exact : (q11EdgeS000G030082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G030082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G030082P07AtanP2 = N3.frac (1093112943993845692589312795585264770561) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_410bf38895272820
  have hBridge2 : q11EdgeS000G030082P07AtanP1 = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6e2bf34e88b3c60b
  have hBridge3 : q11EdgeS000G030082P07AtanDown = N3.frac (5749979009) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5749979009 : Int) * (5749979009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33062258603940622081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P07AtanDown ^ 2) = (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) := pow_two q11EdgeS000G030082P07AtanDown
  have hBridge10 : (q11EdgeS000G030082P07AtanDown ^ 2) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33062258603940622081 : Int) * (33062258603940622081 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (1093112943993845692589312795585264770561 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P07AtanP1 * (q11EdgeS000G030082P07AtanDown ^ 2)) = N3.frac (1093112943993845692589312795585264770561) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1093112943993845692589312795585264770561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (1093112943993845692589312795585264770561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P07AtanP1 * (q11EdgeS000G030082P07AtanDown ^ 2)) = q11EdgeS000G030082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P07AtanDown ^ 2) 1 q11EdgeS000G030082P07AtanP1 q11EdgeS000G030082P07AtanP2 q11EdgeS000G030082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_72ea721c2fc8e8e6 : q11EdgeS000G030082P07AtanP3 = N3.frac (36140782837639388101013027908253146260656582747704075357441) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G030082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P07AtanP3_exact : (q11EdgeS000G030082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G030082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G030082P07AtanP3 = N3.frac (36140782837639388101013027908253146260656582747704075357441) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_72ea721c2fc8e8e6
  have hBridge2 : q11EdgeS000G030082P07AtanP2 = N3.frac (1093112943993845692589312795585264770561) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_410bf38895272820
  have hBridge3 : q11EdgeS000G030082P07AtanDown = N3.frac (5749979009) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5749979009 : Int) * (5749979009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33062258603940622081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P07AtanDown ^ 2) = (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) := pow_two q11EdgeS000G030082P07AtanDown
  have hBridge10 : (q11EdgeS000G030082P07AtanDown ^ 2) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1093112943993845692589312795585264770561 : Int) * (33062258603940622081 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (36140782837639388101013027908253146260656582747704075357441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P07AtanP2 * (q11EdgeS000G030082P07AtanDown ^ 2)) = N3.frac (36140782837639388101013027908253146260656582747704075357441) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36140782837639388101013027908253146260656582747704075357441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (36140782837639388101013027908253146260656582747704075357441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P07AtanP2 * (q11EdgeS000G030082P07AtanDown ^ 2)) = q11EdgeS000G030082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P07AtanDown ^ 2) 2 q11EdgeS000G030082P07AtanP2 q11EdgeS000G030082P07AtanP3 q11EdgeS000G030082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9832f5a54a5fb3d9 : q11EdgeS000G030082P07AtanP4 = N3.frac (1194895908326892429816083261337863192177382534889356607275208107649819972254721) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G030082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P07AtanP4_exact : (q11EdgeS000G030082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G030082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G030082P07AtanP4 = N3.frac (1194895908326892429816083261337863192177382534889356607275208107649819972254721) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9832f5a54a5fb3d9
  have hBridge2 : q11EdgeS000G030082P07AtanP3 = N3.frac (36140782837639388101013027908253146260656582747704075357441) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_72ea721c2fc8e8e6
  have hBridge3 : q11EdgeS000G030082P07AtanDown = N3.frac (5749979009) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5749979009 : Int) * (5749979009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33062258603940622081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P07AtanDown ^ 2) = (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) := pow_two q11EdgeS000G030082P07AtanDown
  have hBridge10 : (q11EdgeS000G030082P07AtanDown ^ 2) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36140782837639388101013027908253146260656582747704075357441 : Int) * (33062258603940622081 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1194895908326892429816083261337863192177382534889356607275208107649819972254721 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P07AtanP3 * (q11EdgeS000G030082P07AtanDown ^ 2)) = N3.frac (1194895908326892429816083261337863192177382534889356607275208107649819972254721) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1194895908326892429816083261337863192177382534889356607275208107649819972254721 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1194895908326892429816083261337863192177382534889356607275208107649819972254721 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P07AtanP3 * (q11EdgeS000G030082P07AtanDown ^ 2)) = q11EdgeS000G030082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P07AtanDown ^ 2) 3 q11EdgeS000G030082P07AtanP3 q11EdgeS000G030082P07AtanP4 q11EdgeS000G030082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c7ad251246240d4b : q11EdgeS000G030082P07AtanP5 = N3.frac (39505957525894244049811199300528815299752595736086770623120323362446916479005516371192360929094401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G030082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P07AtanP5_exact : (q11EdgeS000G030082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G030082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G030082P07AtanP5 = N3.frac (39505957525894244049811199300528815299752595736086770623120323362446916479005516371192360929094401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c7ad251246240d4b
  have hBridge2 : q11EdgeS000G030082P07AtanP4 = N3.frac (1194895908326892429816083261337863192177382534889356607275208107649819972254721) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9832f5a54a5fb3d9
  have hBridge3 : q11EdgeS000G030082P07AtanDown = N3.frac (5749979009) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5749979009 : Int) * (5749979009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33062258603940622081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P07AtanDown ^ 2) = (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) := pow_two q11EdgeS000G030082P07AtanDown
  have hBridge10 : (q11EdgeS000G030082P07AtanDown ^ 2) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1194895908326892429816083261337863192177382534889356607275208107649819972254721 : Int) * (33062258603940622081 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (39505957525894244049811199300528815299752595736086770623120323362446916479005516371192360929094401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P07AtanP4 * (q11EdgeS000G030082P07AtanDown ^ 2)) = N3.frac (39505957525894244049811199300528815299752595736086770623120323362446916479005516371192360929094401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39505957525894244049811199300528815299752595736086770623120323362446916479005516371192360929094401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (39505957525894244049811199300528815299752595736086770623120323362446916479005516371192360929094401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P07AtanP4 * (q11EdgeS000G030082P07AtanDown ^ 2)) = q11EdgeS000G030082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P07AtanDown ^ 2) 4 q11EdgeS000G030082P07AtanP4 q11EdgeS000G030082P07AtanP5 q11EdgeS000G030082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1111cbf42fcee94d : q11EdgeS000G030082P07AtanP6 = N3.frac (1306156184117409741583956139823711684036812440794733874975177246774291556763400338358427338115382959449809671914068481) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G030082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P07AtanP6_exact : (q11EdgeS000G030082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G030082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G030082P07AtanP6 = N3.frac (1306156184117409741583956139823711684036812440794733874975177246774291556763400338358427338115382959449809671914068481) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_1111cbf42fcee94d
  have hBridge2 : q11EdgeS000G030082P07AtanP5 = N3.frac (39505957525894244049811199300528815299752595736086770623120323362446916479005516371192360929094401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c7ad251246240d4b
  have hBridge3 : q11EdgeS000G030082P07AtanDown = N3.frac (5749979009) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5749979009 : Int) * (5749979009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33062258603940622081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G030082P07AtanDown ^ 2) = (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanDown) := pow_two q11EdgeS000G030082P07AtanDown
  have hBridge10 : (q11EdgeS000G030082P07AtanDown ^ 2) = N3.frac (33062258603940622081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39505957525894244049811199300528815299752595736086770623120323362446916479005516371192360929094401 : Int) * (33062258603940622081 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (1306156184117409741583956139823711684036812440794733874975177246774291556763400338358427338115382959449809671914068481 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G030082P07AtanP5 * (q11EdgeS000G030082P07AtanDown ^ 2)) = N3.frac (1306156184117409741583956139823711684036812440794733874975177246774291556763400338358427338115382959449809671914068481) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1306156184117409741583956139823711684036812440794733874975177246774291556763400338358427338115382959449809671914068481 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (1306156184117409741583956139823711684036812440794733874975177246774291556763400338358427338115382959449809671914068481 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G030082P07AtanP5 * (q11EdgeS000G030082P07AtanDown ^ 2)) = q11EdgeS000G030082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G030082P07AtanDown ^ 2) 5 q11EdgeS000G030082P07AtanP5 q11EdgeS000G030082P07AtanP6 q11EdgeS000G030082P07AtanP5_exact hBridge19
def q11EdgeS000G030082P07AtanSeries : QI := ⟨((11759198871253641502823664276391899808054311313071199713387807799166545754292242394389316564000130445457430003070200554823382129576016327797518849271 : Rat) / (45045 * 2 ^ 481)), ((11759198871509426323119717291322076480445993684853677681995713280619466021659937323112075014668817451184725221128493207650224637387873723982874979081 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G030082P07AtanShifted : QI := ⟨((11759198871253641502823664276391899808054311313071199713387807799166545754292242394389316564000130445457430003070200554823382129576016327797518849271 : Rat) / (45045 * 2 ^ 481)), ((11759198871509426323119717291322076480445993684853677681995713280619466021659937323112075014668817451184725221128493207650224637387873723982874979081 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G030082P07AtanPositive : QI := ⟨((8201769484973157348272576052819979512988148017112496767889375578024801250295530601099972987566004614601116592648159548743925231243720460591121233401417343463794139 : Rat) / (859165191650390625 * 2 ^ 481)), ((8201769484978036056572255706930316109916125061102494817263619533919583441043215121462560099047099936815443205162335776527810930495572400926749946445674229147163173 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G030082P07AtanValue : QI := ⟨((1681135803813 : Rat) / 1099511627776), ((1681135803815 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_817070b03db1b5ce : q11EdgeS000G030082P07AtanSeries.lo = N3.frac (11759198871253641502823664276391899808054311313071199713387807799166545754292242394389316564000130445457430003070200554823382129576016327797518849271) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G030082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fdc3c404c0657bff : q11EdgeS000G030082P07AtanSeries.hi = N3.frac (11759198871509426323119717291322076480445993684853677681995713280619466021659937323112075014668817451184725221128493207650224637387873723982874979081) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G030082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P07AtanSeries_exact : atser q11EdgeS000G030082P07AtanRatio = q11EdgeS000G030082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G030082P07AtanRatio q11EdgeS000G030082P07AtanDown q11EdgeS000G030082P07AtanUp q11EdgeS000G030082P07AtanH0 q11EdgeS000G030082P07AtanP6 q11EdgeS000G030082P07AtanSeries
    q11EdgeS000G030082P07AtanDown_exact q11EdgeS000G030082P07AtanUp_exact q11EdgeS000G030082P07AtanH0_exact q11EdgeS000G030082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P07AtanDown = N3.frac (5749979009) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G030082P07AtanUp = N3.frac (45999832073) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G030082P07AtanH0 = N3.frac (8328148193167582079583101697446648543602256716566479733632902831049966851324013498349761367795709384754033349121477) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3ac9c169ce2a0dee
  have hBridge7 : q11EdgeS000G030082P07AtanP6 = N3.frac (1306156184117409741583956139823711684036812440794733874975177246774291556763400338358427338115382959449809671914068481) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_1111cbf42fcee94d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (5749979009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5749979009 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G030082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5749979009 : Int) * (8328148193167582079583101697446648543602256716566479733632902831049966851324013498349761367795709384754033349121477 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (47886677294554874176887402231430498023113397365286521021413102590273982825258901473143784004984457562599996385534461341076293 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanH0) = N3.frac (47886677294554874176887402231430498023113397365286521021413102590273982825258901473143784004984457562599996385534461341076293) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5749979009 : Int) * (1306156184117409741583956139823711684036812440794733874975177246774291556763400338358427338115382959449809671914068481 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (7510370641150645205559862215163011143679711917839775058848499565006589412235483925024454712415197636832703802551070617538515329 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanP6) = N3.frac (7510370641150645205559862215163011143679711917839775058848499565006589412235483925024454712415197636832703802551070617538515329) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7510370641150645205559862215163011143679711917839775058848499565006589412235483925024454712415197636832703802551070617538515329 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (7510370641150645205559862215163011143679711917839775058848499565006589412235483925024454712415197636832703802551070617538515329 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanP6) / (13 : Rat)) = N3.frac (7510370641150645205559862215163011143679711917839775058848499565006589412235483925024454712415197636832703802551070617538515329) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((47886677294554874176887402231430498023113397365286521021413102590273982825258901473143784004984457562599996385534461341076293 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (7510370641150645205559862215163011143679711917839775058848499565006589412235483925024454712415197636832703802551070617538515329 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11759198871253641502823664276391899808054311313071199713387807799166545754292242394389316564000130445457430003070200554823382129576016327797518849271 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanH0) - ((q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanP6) / (13 : Rat))) = N3.frac (11759198871253641502823664276391899808054311313071199713387807799166545754292242394389316564000130445457430003070200554823382129576016327797518849271) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((47886677294554874176887402231430498023113397365286521021413102590273982825258901473143784004984457562599996385534461341076293 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (7510370641150645205559862215163011143679711917839775058848499565006589412235483925024454712415197636832703802551070617538515329 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11759198871253641554870532819565871082584156464150866939088211389796186912112344379884981190792034045876901160107520178074019481254935707339430079241 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanH0) + ((q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanP6) / (13 : Rat))) = N3.frac (11759198871253641554870532819565871082584156464150866939088211389796186912112344379884981190792034045876901160107520178074019481254935707339430079241) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((45999832073 : Int) * 137438953472 - (5749979009 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G030082P07AtanUp - q11EdgeS000G030082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((11759198871253641554870532819565871082584156464150866939088211389796186912112344379884981190792034045876901160107520178074019481254935707339430079241 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11759198871509426323119717291322076480445993684853677681995713280619466021659937323112075014668817451184725221128493207650224637387873723982874979081 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanH0) + ((q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G030082P07AtanUp - q11EdgeS000G030082P07AtanDown)) = N3.frac (11759198871509426323119717291322076480445993684853677681995713280619466021659937323112075014668817451184725221128493207650224637387873723982874979081) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G030082P07AtanSeries.lo = N3.frac (11759198871253641502823664276391899808054311313071199713387807799166545754292242394389316564000130445457430003070200554823382129576016327797518849271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_817070b03db1b5ce
  have hBridge52 : q11EdgeS000G030082P07AtanSeries.hi = N3.frac (11759198871509426323119717291322076480445993684853677681995713280619466021659937323112075014668817451184725221128493207650224637387873723982874979081) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fdc3c404c0657bff
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (11759198871253641502823664276391899808054311313071199713387807799166545754292242394389316564000130445457430003070200554823382129576016327797518849271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (11759198871253641502823664276391899808054311313071199713387807799166545754292242394389316564000130445457430003070200554823382129576016327797518849271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanH0) - ((q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanP6) / (13 : Rat))) = q11EdgeS000G030082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (11759198871509426323119717291322076480445993684853677681995713280619466021659937323112075014668817451184725221128493207650224637387873723982874979081 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (11759198871509426323119717291322076480445993684853677681995713280619466021659937323112075014668817451184725221128493207650224637387873723982874979081 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanH0) + ((q11EdgeS000G030082P07AtanDown * q11EdgeS000G030082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G030082P07AtanUp - q11EdgeS000G030082P07AtanDown)) = q11EdgeS000G030082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b5d428a8e3965044 : q11EdgeS000G030082P07AtanShifted.lo = N3.frac (11759198871253641502823664276391899808054311313071199713387807799166545754292242394389316564000130445457430003070200554823382129576016327797518849271) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G030082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab3f222e2f00fa67 : q11EdgeS000G030082P07AtanShifted.hi = N3.frac (11759198871509426323119717291322076480445993684853677681995713280619466021659937323112075014668817451184725221128493207650224637387873723982874979081) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G030082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P07AtanShifted_exact : atanS q11EdgeS000G030082P07AtanReduced = q11EdgeS000G030082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G030082P07AtanReduced q11EdgeS000G030082P07AtanRatio q11EdgeS000G030082P07AtanIndex q11EdgeS000G030082P07AtanSeries q11EdgeS000G030082P07AtanShifted
    q11EdgeS000G030082P07AtanIndex_exact q11EdgeS000G030082P07AtanRatio_exact q11EdgeS000G030082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P07AtanSeries.lo = N3.frac (11759198871253641502823664276391899808054311313071199713387807799166545754292242394389316564000130445457430003070200554823382129576016327797518849271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_817070b03db1b5ce
  have hBridge5 : q11EdgeS000G030082P07AtanSeries.hi = N3.frac (11759198871509426323119717291322076480445993684853677681995713280619466021659937323112075014668817451184725221128493207650224637387873723982874979081) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fdc3c404c0657bff
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (11759198871253641502823664276391899808054311313071199713387807799166545754292242394389316564000130445457430003070200554823382129576016327797518849271 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11759198871253641502823664276391899808054311313071199713387807799166545754292242394389316564000130445457430003070200554823382129576016327797518849271 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G030082P07AtanSeries.lo) = N3.frac (11759198871253641502823664276391899808054311313071199713387807799166545754292242394389316564000130445457430003070200554823382129576016327797518849271) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (11759198871509426323119717291322076480445993684853677681995713280619466021659937323112075014668817451184725221128493207650224637387873723982874979081 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (11759198871509426323119717291322076480445993684853677681995713280619466021659937323112075014668817451184725221128493207650224637387873723982874979081 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G030082P07AtanSeries.hi) = N3.frac (11759198871509426323119717291322076480445993684853677681995713280619466021659937323112075014668817451184725221128493207650224637387873723982874979081) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G030082P07AtanShifted.lo = N3.frac (11759198871253641502823664276391899808054311313071199713387807799166545754292242394389316564000130445457430003070200554823382129576016327797518849271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b5d428a8e3965044
  have hBridge17 : q11EdgeS000G030082P07AtanShifted.hi = N3.frac (11759198871509426323119717291322076480445993684853677681995713280619466021659937323112075014668817451184725221128493207650224637387873723982874979081) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ab3f222e2f00fa67
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (11759198871253641502823664276391899808054311313071199713387807799166545754292242394389316564000130445457430003070200554823382129576016327797518849271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (11759198871253641502823664276391899808054311313071199713387807799166545754292242394389316564000130445457430003070200554823382129576016327797518849271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G030082P07AtanSeries.lo) = q11EdgeS000G030082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (11759198871509426323119717291322076480445993684853677681995713280619466021659937323112075014668817451184725221128493207650224637387873723982874979081 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (11759198871509426323119717291322076480445993684853677681995713280619466021659937323112075014668817451184725221128493207650224637387873723982874979081 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G030082P07AtanSeries.hi) = q11EdgeS000G030082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G030082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9290ce28fc366668 : q11EdgeS000G030082P07AtanPositive.lo = N3.frac (8201769484973157348272576052819979512988148017112496767889375578024801250295530601099972987566004614601116592648159548743925231243720460591121233401417343463794139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G030082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_149b41e70784ffb7 : q11EdgeS000G030082P07AtanPositive.hi = N3.frac (8201769484978036056572255706930316109916125061102494817263619533919583441043215121462560099047099936815443205162335776527810930495572400926749946445674229147163173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G030082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G030082P07AtanPositive_exact : atanP q11EdgeS000G030082P07AtanMagnitude = q11EdgeS000G030082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G030082P07AtanMagnitude q11EdgeS000G030082P07AtanReduced q11EdgeS000G030082P07AtanShifted q11EdgeS000G030082P07AtanPositive
    q11EdgeS000G030082P07AtanReduced_exact q11EdgeS000G030082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P07AtanMagnitude = N3.frac (1280701902170253803) (53580217750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53580217750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53580217749999999 rfl
  have hInt7 : (1 : Int) * 53580217750000000 < (1280701902170253803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1227121684420253802 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G030082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G030082P07AtanShifted.lo = N3.frac (11759198871253641502823664276391899808054311313071199713387807799166545754292242394389316564000130445457430003070200554823382129576016327797518849271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b5d428a8e3965044
  have hBridge24 : q11EdgeS000G030082P07AtanShifted.hi = N3.frac (11759198871509426323119717291322076480445993684853677681995713280619466021659937323112075014668817451184725221128493207650224637387873723982874979081) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ab3f222e2f00fa67
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (11759198871509426323119717291322076480445993684853677681995713280619466021659937323112075014668817451184725221128493207650224637387873723982874979081 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8201769484973157348272576052819979512988148017112496767889375578024801250295530601099972987566004614601116592648159548743925231243720460591121233401417343463794139 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082P07AtanShifted.hi) = N3.frac (8201769484973157348272576052819979512988148017112496767889375578024801250295530601099972987566004614601116592648159548743925231243720460591121233401417343463794139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (11759198871253641502823664276391899808054311313071199713387807799166545754292242394389316564000130445457430003070200554823382129576016327797518849271 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8201769484978036056572255706930316109916125061102494817263619533919583441043215121462560099047099936815443205162335776527810930495572400926749946445674229147163173 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082P07AtanShifted.lo) = N3.frac (8201769484978036056572255706930316109916125061102494817263619533919583441043215121462560099047099936815443205162335776527810930495572400926749946445674229147163173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G030082P07AtanPositive.lo = N3.frac (8201769484973157348272576052819979512988148017112496767889375578024801250295530601099972987566004614601116592648159548743925231243720460591121233401417343463794139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9290ce28fc366668
  have hBridge46 : q11EdgeS000G030082P07AtanPositive.hi = N3.frac (8201769484978036056572255706930316109916125061102494817263619533919583441043215121462560099047099936815443205162335776527810930495572400926749946445674229147163173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_149b41e70784ffb7
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8201769484973157348272576052819979512988148017112496767889375578024801250295530601099972987566004614601116592648159548743925231243720460591121233401417343463794139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8201769484973157348272576052819979512988148017112496767889375578024801250295530601099972987566004614601116592648159548743925231243720460591121233401417343463794139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G030082P07AtanShifted.hi) = q11EdgeS000G030082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8201769484978036056572255706930316109916125061102494817263619533919583441043215121462560099047099936815443205162335776527810930495572400926749946445674229147163173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8201769484978036056572255706930316109916125061102494817263619533919583441043215121462560099047099936815443205162335776527810930495572400926749946445674229147163173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G030082P07AtanShifted.lo) = q11EdgeS000G030082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G030082P07AtanValue_exact : atanI q11EdgeS000G030082P07AtanArgument = q11EdgeS000G030082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G030082P07AtanArgument q11EdgeS000G030082P07AtanMagnitude q11EdgeS000G030082P07AtanPositive q11EdgeS000G030082P07AtanValue
    q11EdgeS000G030082P07AtanMagnitude_exact q11EdgeS000G030082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P07AtanArgument = N3.frac (1280701902170253803) (53580217750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53580217750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53580217749999999 rfl
  have hInt7 : (0 : Int) * 53580217750000000 ≤ (1280701902170253803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1280701902170253803 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G030082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G030082P07AtanPositive.lo = N3.frac (8201769484973157348272576052819979512988148017112496767889375578024801250295530601099972987566004614601116592648159548743925231243720460591121233401417343463794139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9290ce28fc366668
  have hBridge10 : q11EdgeS000G030082P07AtanPositive.hi = N3.frac (8201769484978036056572255706930316109916125061102494817263619533919583441043215121462560099047099936815443205162335776527810930495572400926749946445674229147163173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_149b41e70784ffb7
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1681135803813 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8201769484973157348272576052819979512988148017112496767889375578024801250295530601099972987566004614601116592648159548743925231243720460591121233401417343463794139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 964991354710587927931479074986088325401345676967676863382120564522273491095740889062319650736776615440667491824311859089136667246761488390126137393967892858404864 rfl
  have hInt13 : (8201769484973157348272576052819979512988148017112496767889375578024801250295530601099972987566004614601116592648159548743925231243720460591121233401417343463794139 : Int) * 1099511627776 < ((1681135803813 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4399204028322549205193217550381388185312063874131857190056093746937262869650121780246121069344361836741888817393666096855895607551576097502430662606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G030082P07AtanPositive.lo) = N3.frac (1681135803813) 1099511627776 := root129_rdn_cert (1681135803813 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1681135803815 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8201769484978036056572255706930316109916125061102494817263619533919583441043215121462560099047099936815443205162335776527810930495572400926749946445674229147163173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 964992475702508505011623245163052486891449256407932965145423387024670617135850894930974909949104636436027268989856229875816693419581950152462043411404597911093247 rfl
  have hInt17 : (8201769484978036056572255706930316109916125061102494817263619533919583441043215121462560099047099936815443205162335776527810930495572400926749946445674229147163173 : Int) * 1099511627776 ≤ (1681135803815 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4399202907330628628113073380204424023821960294691601088292790924434865743610011774377465810132033815746529040228121726069215581378755635740094756588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G030082P07AtanPositive.hi) = N3.frac (1681135803815) 1099511627776 := root129_rup_cert (1681135803815 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G030082P07AtanValue.lo = N3.frac (1681135803813) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G030082P07AtanValue.hi = N3.frac (1681135803815) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1681135803813 : Int) * 1099511627776 = (1681135803813 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G030082P07AtanPositive.lo) = q11EdgeS000G030082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1681135803815 : Int) * 1099511627776 = (1681135803815 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G030082P07AtanPositive.hi) = q11EdgeS000G030082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G030082P07 : EV := ⟨⟨((-968692963073 : Rat) / 1099511627776), ((-484346481535 : Rat) / 549755813888)⟩, ⟨((544775867041 : Rat) / 2199023255552), ((136193966761 : Rat) / 549755813888)⟩, ⟨((1681135803813 : Rat) / 1099511627776), ((1681135803815 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G030082P07AtU_exact : edge q11EdgeS000G030082P07U q11EdgeS000G030082Y = q11EdgeS000G030082P07 := by
  refine q11Edge082_exact q11EdgeS000G030082P07U q11EdgeS000G030082Y q11EdgeS000G030082P07LogArgument q11EdgeS000G030082P07AtanArgument q11EdgeS000G030082P07LogValue q11EdgeS000G030082P07AtanValue q11EdgeS000G030082P07
    q11EdgeS000G030082P07LogArgument_exact q11EdgeS000G030082P07AtanArgument_exact q11EdgeS000G030082P07LogValue_exact q11EdgeS000G030082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G030082P07U = N3.frac (1280701902170253803) (1000547441836375625) := rfl
  have hBridge5 : q11EdgeS000G030082Y = N3.frac (85728348400000) (1600875906938201) := rfl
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
  have hInt17 : 0 < (1000547441836375625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000547441836375624 rfl
  have hInt18 : (0 : Int) * 1000547441836375625 ≤ (1280701902170253803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1280701902170253803 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G030082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600875906938201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600875906938200 rfl
  have hInt22 : (0 : Int) * 1600875906938201 ≤ (85728348400000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85728348400000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G030082P07LogValue.lo = N3.frac (544775867041) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G030082P07LogValue.hi = N3.frac (136193966761) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (544775867041 : Int) * (2199023255552 : Int) = (544775867041 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P07LogValue.lo) = N3.frac (544775867041) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (136193966761 : Int) * (549755813888 : Int) = (136193966761 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P07LogValue.hi) = N3.frac (136193966761) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G030082P07AtanValue.lo = N3.frac (1681135803813) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G030082P07AtanValue.hi = N3.frac (1681135803815) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((544775867041 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654247388511 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1654247388511) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1000547441836375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2200227092881252092183838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1280701902170253803 : Int) * (-1654247388511 : Int) * (2200227092881252092183838720000 : Int) = (-2118597777126212556918816257333 : Int) * 1000547441836375625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P07LogValue.lo) - (1 : Rat))) = N3.frac (-2118597777126212556918816257333) (2200227092881252092183838720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (85728348400000 : Int) * (1681135803813 : Int) * (13751419330507825576148992 : Int) = (1125945280445272753509375 : Int) * 1600875906938201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G030082Y * q11EdgeS000G030082P07AtanValue.lo) = N3.frac (1125945280445272753509375) (13751419330507825576148992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2200227092881252092183838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2200227092881252092183838720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2118597777126212556918816257333 : Int) * 13751419330507825576148992 + (1125945280445272753509375 : Int) * 2200227092881252092183838720000) * (2200227092881252092183838720000 : Int) = (-1938446532254968916357316257333 : Int) * 2200227092881252092183838720000 * 13751419330507825576148992 := rfl
  have hBridge57 : ((q11EdgeS000G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P07AtanValue.lo)) = N3.frac (-1938446532254968916357316257333) (2200227092881252092183838720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((136193966761 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-413561847127 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P07LogValue.hi) - (1 : Rat)) = N3.frac (-413561847127) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1000547441836375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (550056773220313023045959680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1280701902170253803 : Int) * (-413561847127 : Int) * (550056773220313023045959680000 : Int) = (-529649444280592612803076373981 : Int) * 1000547441836375625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P07LogValue.hi) - (1 : Rat))) = N3.frac (-529649444280592612803076373981) (550056773220313023045959680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600875906938201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (85728348400000 : Int) * (1681135803815 : Int) * (13751419330507825576148992 : Int) = (1125945280446612258953125 : Int) * 1600875906938201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G030082Y * q11EdgeS000G030082P07AtanValue.hi) = N3.frac (1125945280446612258953125) (13751419330507825576148992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (550056773220313023045959680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13751419330507825576148992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (550056773220313023045959680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-529649444280592612803076373981 : Int) * 13751419330507825576148992 + (1125945280446612258953125 : Int) * 550056773220313023045959680000) * (550056773220313023045959680000 : Int) = (-484611633062728122444951373981 : Int) * 550056773220313023045959680000 * 13751419330507825576148992 := rfl
  have hBridge77 : ((q11EdgeS000G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P07AtanValue.hi)) = N3.frac (-484611633062728122444951373981) (550056773220313023045959680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2200227092881252092183838720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-968692963073 : Int) * 2200227092881252092183838720000 ≤ (-1938446532254968916357316257333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229513019527682573312660078592 rfl
  have hInt80 : (-1938446532254968916357316257333 : Int) * 1099511627776 < ((-968692963073 : Int)+1) * 2200227092881252092183838720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1970714073353569518871178641407 rfl
  have hBridge81 : (rdn ((q11EdgeS000G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P07AtanValue.lo))) = N3.frac (-968692963073) 1099511627776 := root129_rdn_cert (-968692963073 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (550056773220313023045959680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-968692963070 : Int)-1) * 550056773220313023045959680000 < (-484611633062728122444951373981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72286755739466074977933983743 rfl
  have hInt84 : (-484611633062728122444951373981 : Int) * 1099511627776 ≤ (-968692963070 : Int) * 550056773220313023045959680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 477770017480846948068025696256 rfl
  have hBridge85 : (rup ((q11EdgeS000G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P07AtanValue.hi))) = N3.frac (-968692963070) 1099511627776 := root129_rup_cert (-968692963070 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G030082P07.g.lo = N3.frac (-968692963073) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-968692963073 : Int) * 1099511627776 = (-968692963073 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P07AtanValue.lo))) = q11EdgeS000G030082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G030082P07.g.hi = N3.frac (-484346481535) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-968692963070 : Int) * 549755813888 = (-484346481535 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G030082Y * q11EdgeS000G030082P07AtanValue.hi))) = q11EdgeS000G030082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G030082P07.l.lo = N3.frac (544775867041) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (544775867041 : Int) * 2199023255552 = (544775867041 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P07LogValue.lo) = q11EdgeS000G030082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G030082P07.l.hi = N3.frac (136193966761) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (136193966761 : Int) * 549755813888 = (136193966761 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G030082P07LogValue.hi) = q11EdgeS000G030082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G030082P07.a.lo = N3.frac (1681135803813) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1681135803813 : Int) * 1099511627776 = (1681135803813 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G030082P07AtanValue.lo = q11EdgeS000G030082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G030082P07.a.hi = N3.frac (1681135803815) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1681135803815 : Int) * 1099511627776 = (1681135803815 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G030082P07AtanValue.hi = q11EdgeS000G030082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G030082P07_exact : edge (q11EdgeS000G030082X - pinnedEdge 7) q11EdgeS000G030082Y = q11EdgeS000G030082P07 := by
  rw [q11EdgeS000G030082P07U_exact]
  exact q11EdgeS000G030082P07AtU_exact

end Li2Lean.P0.Q11Data
end
