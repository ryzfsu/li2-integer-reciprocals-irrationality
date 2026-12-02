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
def q11EdgeS002G038082P07U : Rat := ((198563699639696647523 : Rat) / 157547875125708400625)
def q11EdgeS002G038082P07LogArgument : Rat := ((40491009525029826505213076631165302035529 : Rat) / 24821332956625807792037445737695500390625)
def q11EdgeS002G038082P07AtanArgument : Rat := ((198563699639696647523 : Rat) / 32610837315625000000)
theorem q11EdgeS002G038082P07U_exact : q11EdgeS002G038082X - pinnedEdge 7 = q11EdgeS002G038082P07U := by
  have hBridge1 : q11EdgeS002G038082X = N3.frac (3006440473248948785809) (1260383001005667205000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157547875125708400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006440473248948785809 : Int) * 32 - (36 : Int) * 1260383001005667205000) * (157547875125708400625 : Int) = (198563699639696647523 : Int) * 1260383001005667205000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G038082X - pinnedEdge 7) = N3.frac (198563699639696647523) (157547875125708400625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G038082P07U = N3.frac (198563699639696647523) (157547875125708400625) := rfl
  have hInt9 : (157547875125708400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (157547875125708400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (198563699639696647523 : Int) * 157547875125708400625 = (198563699639696647523 : Int) * 157547875125708400625 := rfl
  have hBridge12 : (q11EdgeS002G038082X - pinnedEdge 7) = q11EdgeS002G038082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G038082P07LogArgument_exact : q11EdgeS002G038082P07U ^ 2 + q11EdgeS002G038082Y ^ 2 = q11EdgeS002G038082P07LogArgument := by
  have hBridge1 : q11EdgeS002G038082P07U = N3.frac (198563699639696647523) (157547875125708400625) := rfl
  have hInt2 : (157547875125708400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (157547875125708400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24821332956625807792037445737695500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (198563699639696647523 : Int) * (198563699639696647523 : Int) * (24821332956625807792037445737695500390625 : Int) = (39427542814603666549343936006165302035529 : Int) * 157547875125708400625 * 157547875125708400625 := rfl
  have hBridge6 : (q11EdgeS002G038082P07U * q11EdgeS002G038082P07U) = N3.frac (39427542814603666549343936006165302035529) (24821332956625807792037445737695500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P07U ^ 2) = (q11EdgeS002G038082P07U * q11EdgeS002G038082P07U) := pow_two q11EdgeS002G038082P07U
  have hBridge8 : (q11EdgeS002G038082P07U ^ 2) = N3.frac (39427542814603666549343936006165302035529) (24821332956625807792037445737695500390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt10 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52177339705000000 : Int) * (52177339705000000 : Int) * (63542612368962067947615861088500481 : Int) = (2722474778690969487025000000000000 : Int) * 252076600201133441 * 252076600201133441 := rfl
  have hBridge14 : (q11EdgeS002G038082Y * q11EdgeS002G038082Y) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G038082Y ^ 2) = (q11EdgeS002G038082Y * q11EdgeS002G038082Y) := pow_two q11EdgeS002G038082Y
  have hBridge16 : (q11EdgeS002G038082Y ^ 2) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := hBridge15.trans hBridge14
  have hInt17 : (24821332956625807792037445737695500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24821332956625807792037445737695500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((39427542814603666549343936006165302035529 : Int) * 63542612368962067947615861088500481 + (2722474778690969487025000000000000 : Int) * 24821332956625807792037445737695500390625) * (24821332956625807792037445737695500390625 : Int) = (40491009525029826505213076631165302035529 : Int) * 24821332956625807792037445737695500390625 * 63542612368962067947615861088500481 := rfl
  have hBridge21 : ((q11EdgeS002G038082P07U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = N3.frac (40491009525029826505213076631165302035529) (24821332956625807792037445737695500390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G038082P07LogArgument = N3.frac (40491009525029826505213076631165302035529) (24821332956625807792037445737695500390625) := rfl
  have hInt23 : (24821332956625807792037445737695500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24821332956625807792037445737695500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40491009525029826505213076631165302035529 : Int) * 24821332956625807792037445737695500390625 = (40491009525029826505213076631165302035529 : Int) * 24821332956625807792037445737695500390625 := rfl
  have hBridge26 : ((q11EdgeS002G038082P07U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = q11EdgeS002G038082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G038082P07AtanArgument_exact : q11EdgeS002G038082P07U / q11EdgeS002G038082Y = q11EdgeS002G038082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G038082P07U = N3.frac (198563699639696647523) (157547875125708400625) := rfl
  have hBridge2 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt3 : (157547875125708400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32610837315625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52177339705000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (198563699639696647523 : Int) * 252076600201133441 * (32610837315625000000 : Int) = (198563699639696647523 : Int) * 157547875125708400625 * (52177339705000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G038082P07U / q11EdgeS002G038082Y) = N3.frac (198563699639696647523) (32610837315625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G038082P07AtanArgument = N3.frac (198563699639696647523) (32610837315625000000) := rfl
  have hInt10 : (32610837315625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32610837315625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (198563699639696647523 : Int) * 32610837315625000000 = (198563699639696647523 : Int) * 32610837315625000000 := rfl
  have hBridge13 : (q11EdgeS002G038082P07U / q11EdgeS002G038082Y) = q11EdgeS002G038082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G038082P07LogK : Int := 1
def q11EdgeS002G038082P07LogDown : Rat := ((896815974205 : Rat) / 1099511627776)
def q11EdgeS002G038082P07LogUp : Rat := ((448407987103 : Rat) / 549755813888)
def q11EdgeS002G038082P07LogY : Rat := ((-202695653571 : Rat) / 1996327601981)
theorem q11EdgeS002G038082P07LogK_exact : logRed q11EdgeS002G038082P07LogArgument = q11EdgeS002G038082P07LogK := by
  have hBridge1 : q11EdgeS002G038082P07LogArgument = N3.frac (40491009525029826505213076631165302035529) (24821332956625807792037445737695500390625) := rfl
  have hInt2 : (24821332956625807792037445737695500390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7454648840388957814844258776326478481556 : Int) * 40491009525029826505213076631165302035529 + (12160759364914243558021345120128192763861 : Int) * 24821332956625807792037445737695500390625 = 1 := rfl
  have hBridge4 : q11EdgeS002G038082P07LogArgument.num = (40491009525029826505213076631165302035529 : Int) ∧ q11EdgeS002G038082P07LogArgument.den = (24821332956625807792037445737695500390625 : Nat) := N3.canonical hInt2 (-7454648840388957814844258776326478481556) (12160759364914243558021345120128192763861) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40491009525029826505213076631165302035529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40491009525029826505213076631165302035529 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40491009525029826505213076631165302035529 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24821332956625807792037445737695500390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24821332956625807792037445737695500390625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24821332956625807792037445737695500390625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24821332956625807792037445737695500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24821332956625807792037445737695500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40491009525029826505213076631165302035529 : Int) * 1 * (24821332956625807792037445737695500390625 : Int) = (40491009525029826505213076631165302035529 : Int) * 24821332956625807792037445737695500390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G038082P07LogArgument / pow2z (0 : Int)) = N3.frac (40491009525029826505213076631165302035529) (24821332956625807792037445737695500390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24821332956625807792037445737695500390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24821332956625807792037445737695500390624 rfl
  have hInt41 : (4 : Int) * 24821332956625807792037445737695500390625 < (40491009525029826505213076631165302035529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22187696748586248347489446942713904544086 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G038082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G038082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G038082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40491009525029826505213076631165302035529 : Int) - (Nat.log2 24821332956625807792037445737695500390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G038082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G038082P07LogDown_exact : rdn (q11EdgeS002G038082P07LogArgument / pow2z q11EdgeS002G038082P07LogK) = q11EdgeS002G038082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G038082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G038082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P07LogArgument = N3.frac (40491009525029826505213076631165302035529) (24821332956625807792037445737695500390625) := rfl
  have hInt10 : (24821332956625807792037445737695500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49642665913251615584074891475391000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40491009525029826505213076631165302035529 : Int) * 1 * (49642665913251615584074891475391000781250 : Int) = (40491009525029826505213076631165302035529 : Int) * 24821332956625807792037445737695500390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P07LogArgument / pow2z q11EdgeS002G038082P07LogK) = N3.frac (40491009525029826505213076631165302035529) (49642665913251615584074891475391000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49642665913251615584074891475391000781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (896815974205 : Int) * 49642665913251615584074891475391000781250 ≤ (40491009525029826505213076631165302035529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32971506375415354271157463888542127597254 rfl
  have hInt18 : (40491009525029826505213076631165302035529 : Int) * 1099511627776 < ((896815974205 : Int)+1) * 49642665913251615584074891475391000781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16671159537836261312917427586848873183995 rfl
  have hBridge19 : (rdn (q11EdgeS002G038082P07LogArgument / pow2z q11EdgeS002G038082P07LogK)) = N3.frac (896815974205) 1099511627776 := root129_rdn_cert (896815974205 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082P07LogDown = N3.frac (896815974205) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (896815974205 : Int) * 1099511627776 = (896815974205 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G038082P07LogArgument / pow2z q11EdgeS002G038082P07LogK)) = q11EdgeS002G038082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082P07LogUp_exact : rup (q11EdgeS002G038082P07LogArgument / pow2z q11EdgeS002G038082P07LogK) = q11EdgeS002G038082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G038082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G038082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P07LogArgument = N3.frac (40491009525029826505213076631165302035529) (24821332956625807792037445737695500390625) := rfl
  have hInt10 : (24821332956625807792037445737695500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49642665913251615584074891475391000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40491009525029826505213076631165302035529 : Int) * 1 * (49642665913251615584074891475391000781250 : Int) = (40491009525029826505213076631165302035529 : Int) * 24821332956625807792037445737695500390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P07LogArgument / pow2z q11EdgeS002G038082P07LogK) = N3.frac (40491009525029826505213076631165302035529) (49642665913251615584074891475391000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49642665913251615584074891475391000781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((896815974206 : Int)-1) * 49642665913251615584074891475391000781250 < (40491009525029826505213076631165302035529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32971506375415354271157463888542127597253 rfl
  have hInt18 : (40491009525029826505213076631165302035529 : Int) * 1099511627776 ≤ (896815974206 : Int) * 49642665913251615584074891475391000781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16671159537836261312917427586848873183996 rfl
  have hBridge19 : (rup (q11EdgeS002G038082P07LogArgument / pow2z q11EdgeS002G038082P07LogK)) = N3.frac (896815974206) 1099511627776 := root129_rup_cert (896815974206 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082P07LogUp = N3.frac (448407987103) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (896815974206 : Int) * 549755813888 = (448407987103 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G038082P07LogArgument / pow2z q11EdgeS002G038082P07LogK)) = q11EdgeS002G038082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082P07LogY_exact : logCoordinate q11EdgeS002G038082P07LogDown = q11EdgeS002G038082P07LogY := by
  have hBridge1 : q11EdgeS002G038082P07LogDown = N3.frac (896815974205) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((896815974205 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-202695653571 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G038082P07LogDown - (1 : Rat)) = N3.frac (-202695653571) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((896815974205 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1996327601981 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G038082P07LogDown + (1 : Rat)) = N3.frac (1996327601981) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-202695653571 : Int) * 1099511627776 * (1996327601981 : Int) = (-202695653571 : Int) * 1099511627776 * (1996327601981 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G038082P07LogDown - (1 : Rat)) / (q11EdgeS002G038082P07LogDown + (1 : Rat))) = N3.frac (-202695653571) (1996327601981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G038082P07LogDown = ((q11EdgeS002G038082P07LogDown - (1 : Rat)) / (q11EdgeS002G038082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G038082P07LogDown = N3.frac (-202695653571) (1996327601981) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G038082P07LogY = N3.frac (-202695653571) (1996327601981) := rfl
  have hInt23 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-202695653571 : Int) * 1996327601981 = (-202695653571 : Int) * 1996327601981 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G038082P07LogDown = q11EdgeS002G038082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G038082P07LogH0 : Rat := ((388398876391281709784321351232821694285884054461257797786409362602192278108097547008385386071214286640769570813486505137297132 : Rat) / 387060492433074161899768238146366158847787261545950731136900336385247231498707507006605436275788044062194210554707267370953385)
def q11EdgeS002G038082P07LogH1 : Rat := ((97726670980397430061586584348388292362627567026194522571185483769515367311184074320206383389298331201 : Rat) / 291364392972367846115358495375987419614397454919107906774377690804626710949302616253908756453702592355)
def q11EdgeS002G038082P07LogH2 : Rat := ((4910136537776163076526150542113274834651177663797490356947774286055682237792 : Rat) / 24369779444986341145531753822062573236759778314945758894153127927338791284185)
def q11EdgeS002G038082P07LogH3 : Rat := ((176123567400781397778569629995448080866476357218151 : Rat) / 1222976103851374635159436215712060249913109125690717)
def q11EdgeS002G038082P07LogH4 : Rat := ((44208332590532483111836340 : Rat) / 394547065548689785557311739)
def q11EdgeS002G038082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082P07LogP1 : Rat := ((41085527976574845052041 : Rat) / 3985323894431209955124361)
def q11EdgeS002G038082P07LogP2 : Rat := ((1688020609113914281511321809631888019998265681 : Rat) / 15882806543524345911161509294961821427442975658321)
def q11EdgeS002G038082P07LogP3 : Rat := ((69353217960784636078791720344422470417126533072115179140124189304921 : Rat) / 63298128428535951027355204732630060355220203415443529595202929681399457881)
def q11EdgeS002G038082P07LogP4 : Rat := ((2849413576793310190714054226511844036543674017517300302937345961560402467202086247862393761 : Rat) / 252263543699019780186457571754101662003807320276283901969158173856819663159569364721998923336539041)
def q11EdgeS002G038082P07LogP5 : Rat := ((117069661226173741506066252686215085195553182179621179456694674517140379884486347723938937130709585902548878716201 : Rat) / 1005351928397595225713683735445106906098148731288183717238702172429213588308331187030143990326722192369335611830408486677801)
def q11EdgeS002G038082P07LogP6 : Rat := ((4809868841516100635584059482756337369097724863929207643321973021078634819541984606023157190525395560546956145329315420079336761114816241 : Rat) / 4006653062555431145105583824184225024567862324941044848124496136445816240405796991901909191249568168412139735382940068859951861871888098520693010161)
theorem q11EdgeS002G038082P07LogH6_exact : hsum (q11EdgeS002G038082P07LogY ^ 2) 6 0 = q11EdgeS002G038082P07LogH6 := by
  have hBridge1 : q11EdgeS002G038082P07LogY = N3.frac (-202695653571) (1996327601981) := rfl
  have hInt2 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202695653571 : Int) * (-202695653571 : Int) * (3985323894431209955124361 : Int) = (41085527976574845052041 : Int) * 1996327601981 * 1996327601981 := rfl
  have hBridge6 : (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) = N3.frac (41085527976574845052041) (3985323894431209955124361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P07LogY ^ 2) = (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) := pow_two q11EdgeS002G038082P07LogY
  have hBridge8 : (q11EdgeS002G038082P07LogY ^ 2) = N3.frac (41085527976574845052041) (3985323894431209955124361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G038082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G038082P07LogH5_exact : hsum (q11EdgeS002G038082P07LogY ^ 2) 5 1 = q11EdgeS002G038082P07LogH5 := by
  have hBridge1 : q11EdgeS002G038082P07LogY = N3.frac (-202695653571) (1996327601981) := rfl
  have hInt2 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202695653571 : Int) * (-202695653571 : Int) * (3985323894431209955124361 : Int) = (41085527976574845052041 : Int) * 1996327601981 * 1996327601981 := rfl
  have hBridge6 : (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) = N3.frac (41085527976574845052041) (3985323894431209955124361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P07LogY ^ 2) = (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) := pow_two q11EdgeS002G038082P07LogY
  have hBridge8 : (q11EdgeS002G038082P07LogY ^ 2) = N3.frac (41085527976574845052041) (3985323894431209955124361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41085527976574845052041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3985323894431209955124361 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G038082P07LogY ^ 2) * q11EdgeS002G038082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082P07LogY ^ 2) * q11EdgeS002G038082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082P07LogY ^ 2) * q11EdgeS002G038082P07LogH6)) = q11EdgeS002G038082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P07LogY ^ 2) 5 0 q11EdgeS002G038082P07LogH6 q11EdgeS002G038082P07LogH5 q11EdgeS002G038082P07LogH6_exact hBridge32
theorem q11EdgeS002G038082P07LogH4_exact : hsum (q11EdgeS002G038082P07LogY ^ 2) 4 2 = q11EdgeS002G038082P07LogH4 := by
  have hBridge1 : q11EdgeS002G038082P07LogY = N3.frac (-202695653571) (1996327601981) := rfl
  have hInt2 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202695653571 : Int) * (-202695653571 : Int) * (3985323894431209955124361 : Int) = (41085527976574845052041 : Int) * 1996327601981 * 1996327601981 := rfl
  have hBridge6 : (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) = N3.frac (41085527976574845052041) (3985323894431209955124361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P07LogY ^ 2) = (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) := pow_two q11EdgeS002G038082P07LogY
  have hBridge8 : (q11EdgeS002G038082P07LogY ^ 2) = N3.frac (41085527976574845052041) (3985323894431209955124361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P07LogH4 = N3.frac (44208332590532483111836340) (394547065548689785557311739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43838562838743309506367971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41085527976574845052041 : Int) * (1 : Int) * (43838562838743309506367971 : Int) = (41085527976574845052041 : Int) * 3985323894431209955124361 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G038082P07LogY ^ 2) * q11EdgeS002G038082P07LogH5) = N3.frac (41085527976574845052041) (43838562838743309506367971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43838562838743309506367971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (394547065548689785557311739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43838562838743309506367971 + (41085527976574845052041 : Int) * 9) * (394547065548689785557311739 : Int) = (44208332590532483111836340 : Int) * 9 * 43838562838743309506367971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082P07LogY ^ 2) * q11EdgeS002G038082P07LogH5)) = N3.frac (44208332590532483111836340) (394547065548689785557311739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (394547065548689785557311739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (394547065548689785557311739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44208332590532483111836340 : Int) * 394547065548689785557311739 = (44208332590532483111836340 : Int) * 394547065548689785557311739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082P07LogY ^ 2) * q11EdgeS002G038082P07LogH5)) = q11EdgeS002G038082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P07LogY ^ 2) 4 1 q11EdgeS002G038082P07LogH5 q11EdgeS002G038082P07LogH4 q11EdgeS002G038082P07LogH5_exact hBridge32
theorem q11EdgeS002G038082P07LogH3_exact : hsum (q11EdgeS002G038082P07LogY ^ 2) 3 3 = q11EdgeS002G038082P07LogH3 := by
  have hBridge1 : q11EdgeS002G038082P07LogY = N3.frac (-202695653571) (1996327601981) := rfl
  have hInt2 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202695653571 : Int) * (-202695653571 : Int) * (3985323894431209955124361 : Int) = (41085527976574845052041 : Int) * 1996327601981 * 1996327601981 := rfl
  have hBridge6 : (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) = N3.frac (41085527976574845052041) (3985323894431209955124361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P07LogY ^ 2) = (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) := pow_two q11EdgeS002G038082P07LogY
  have hBridge8 : (q11EdgeS002G038082P07LogY ^ 2) = N3.frac (41085527976574845052041) (3985323894431209955124361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P07LogH3 = N3.frac (176123567400781397778569629995448080866476357218151) (1222976103851374635159436215712060249913109125690717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P07LogH4 = N3.frac (44208332590532483111836340) (394547065548689785557311739) := rfl
  have hInt19 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (394547065548689785557311739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (174710871978767805022776602244580035701872732241531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41085527976574845052041 : Int) * (44208332590532483111836340 : Int) * (174710871978767805022776602244580035701872732241531 : Int) = (201813631716227536541861107266863594943374996660 : Int) * 3985323894431209955124361 * 394547065548689785557311739 := rfl
  have hBridge23 : ((q11EdgeS002G038082P07LogY ^ 2) * q11EdgeS002G038082P07LogH4) = N3.frac (201813631716227536541861107266863594943374996660) (174710871978767805022776602244580035701872732241531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (174710871978767805022776602244580035701872732241531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1222976103851374635159436215712060249913109125690717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 174710871978767805022776602244580035701872732241531 + (201813631716227536541861107266863594943374996660 : Int) * 7) * (1222976103851374635159436215712060249913109125690717 : Int) = (176123567400781397778569629995448080866476357218151 : Int) * 7 * 174710871978767805022776602244580035701872732241531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082P07LogY ^ 2) * q11EdgeS002G038082P07LogH4)) = N3.frac (176123567400781397778569629995448080866476357218151) (1222976103851374635159436215712060249913109125690717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1222976103851374635159436215712060249913109125690717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1222976103851374635159436215712060249913109125690717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (176123567400781397778569629995448080866476357218151 : Int) * 1222976103851374635159436215712060249913109125690717 = (176123567400781397778569629995448080866476357218151 : Int) * 1222976103851374635159436215712060249913109125690717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082P07LogY ^ 2) * q11EdgeS002G038082P07LogH4)) = q11EdgeS002G038082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P07LogY ^ 2) 3 2 q11EdgeS002G038082P07LogH4 q11EdgeS002G038082P07LogH3 q11EdgeS002G038082P07LogH4_exact hBridge32
theorem q11EdgeS002G038082P07LogH2_exact : hsum (q11EdgeS002G038082P07LogY ^ 2) 2 4 = q11EdgeS002G038082P07LogH2 := by
  have hBridge1 : q11EdgeS002G038082P07LogY = N3.frac (-202695653571) (1996327601981) := rfl
  have hInt2 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202695653571 : Int) * (-202695653571 : Int) * (3985323894431209955124361 : Int) = (41085527976574845052041 : Int) * 1996327601981 * 1996327601981 := rfl
  have hBridge6 : (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) = N3.frac (41085527976574845052041) (3985323894431209955124361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P07LogY ^ 2) = (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) := pow_two q11EdgeS002G038082P07LogY
  have hBridge8 : (q11EdgeS002G038082P07LogY ^ 2) = N3.frac (41085527976574845052041) (3985323894431209955124361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P07LogH2 = N3.frac (4910136537776163076526150542113274834651177663797490356947774286055682237792) (24369779444986341145531753822062573236759778314945758894153127927338791284185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P07LogH3 = N3.frac (176123567400781397778569629995448080866476357218151) (1222976103851374635159436215712060249913109125690717) := rfl
  have hInt19 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1222976103851374635159436215712060249913109125690717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4873955888997268229106350764412514647351955662989151778830625585467758256837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41085527976574845052041 : Int) * (176123567400781397778569629995448080866476357218151 : Int) * (4873955888997268229106350764412514647351955662989151778830625585467758256837 : Int) = (7236129755778969483959955540152037459844400161667715623429740117584796191 : Int) * 3985323894431209955124361 * 1222976103851374635159436215712060249913109125690717 := rfl
  have hBridge23 : ((q11EdgeS002G038082P07LogY ^ 2) * q11EdgeS002G038082P07LogH3) = N3.frac (7236129755778969483959955540152037459844400161667715623429740117584796191) (4873955888997268229106350764412514647351955662989151778830625585467758256837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4873955888997268229106350764412514647351955662989151778830625585467758256837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24369779444986341145531753822062573236759778314945758894153127927338791284185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4873955888997268229106350764412514647351955662989151778830625585467758256837 + (7236129755778969483959955540152037459844400161667715623429740117584796191 : Int) * 5) * (24369779444986341145531753822062573236759778314945758894153127927338791284185 : Int) = (4910136537776163076526150542113274834651177663797490356947774286055682237792 : Int) * 5 * 4873955888997268229106350764412514647351955662989151778830625585467758256837 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082P07LogY ^ 2) * q11EdgeS002G038082P07LogH3)) = N3.frac (4910136537776163076526150542113274834651177663797490356947774286055682237792) (24369779444986341145531753822062573236759778314945758894153127927338791284185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24369779444986341145531753822062573236759778314945758894153127927338791284185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24369779444986341145531753822062573236759778314945758894153127927338791284185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4910136537776163076526150542113274834651177663797490356947774286055682237792 : Int) * 24369779444986341145531753822062573236759778314945758894153127927338791284185 = (4910136537776163076526150542113274834651177663797490356947774286055682237792 : Int) * 24369779444986341145531753822062573236759778314945758894153127927338791284185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082P07LogY ^ 2) * q11EdgeS002G038082P07LogH3)) = q11EdgeS002G038082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P07LogY ^ 2) 2 3 q11EdgeS002G038082P07LogH3 q11EdgeS002G038082P07LogH2 q11EdgeS002G038082P07LogH3_exact hBridge32
theorem q11EdgeS002G038082P07LogH1_exact : hsum (q11EdgeS002G038082P07LogY ^ 2) 1 5 = q11EdgeS002G038082P07LogH1 := by
  have hBridge1 : q11EdgeS002G038082P07LogY = N3.frac (-202695653571) (1996327601981) := rfl
  have hInt2 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202695653571 : Int) * (-202695653571 : Int) * (3985323894431209955124361 : Int) = (41085527976574845052041 : Int) * 1996327601981 * 1996327601981 := rfl
  have hBridge6 : (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) = N3.frac (41085527976574845052041) (3985323894431209955124361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P07LogY ^ 2) = (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) := pow_two q11EdgeS002G038082P07LogY
  have hBridge8 : (q11EdgeS002G038082P07LogY ^ 2) = N3.frac (41085527976574845052041) (3985323894431209955124361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P07LogH1 = N3.frac (97726670980397430061586584348388292362627567026194522571185483769515367311184074320206383389298331201) (291364392972367846115358495375987419614397454919107906774377690804626710949302616253908756453702592355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P07LogH2 = N3.frac (4910136537776163076526150542113274834651177663797490356947774286055682237792) (24369779444986341145531753822062573236759778314945758894153127927338791284185) := rfl
  have hInt19 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24369779444986341145531753822062573236759778314945758894153127927338791284185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97121464324122615371786165125329139871465818306369302258125896934875570316434205417969585484567530785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41085527976574845052041 : Int) * (4910136537776163076526150542113274834651177663797490356947774286055682237792 : Int) * (97121464324122615371786165125329139871465818306369302258125896934875570316434205417969585484567530785 : Int) = (201735552091604896600139741019717497053916239941740104353195611546598998249956300745599301576933472 : Int) * 3985323894431209955124361 * 24369779444986341145531753822062573236759778314945758894153127927338791284185 := rfl
  have hBridge23 : ((q11EdgeS002G038082P07LogY ^ 2) * q11EdgeS002G038082P07LogH2) = N3.frac (201735552091604896600139741019717497053916239941740104353195611546598998249956300745599301576933472) (97121464324122615371786165125329139871465818306369302258125896934875570316434205417969585484567530785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97121464324122615371786165125329139871465818306369302258125896934875570316434205417969585484567530785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (291364392972367846115358495375987419614397454919107906774377690804626710949302616253908756453702592355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 97121464324122615371786165125329139871465818306369302258125896934875570316434205417969585484567530785 + (201735552091604896600139741019717497053916239941740104353195611546598998249956300745599301576933472 : Int) * 3) * (291364392972367846115358495375987419614397454919107906774377690804626710949302616253908756453702592355 : Int) = (97726670980397430061586584348388292362627567026194522571185483769515367311184074320206383389298331201 : Int) * 3 * 97121464324122615371786165125329139871465818306369302258125896934875570316434205417969585484567530785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082P07LogY ^ 2) * q11EdgeS002G038082P07LogH2)) = N3.frac (97726670980397430061586584348388292362627567026194522571185483769515367311184074320206383389298331201) (291364392972367846115358495375987419614397454919107906774377690804626710949302616253908756453702592355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (291364392972367846115358495375987419614397454919107906774377690804626710949302616253908756453702592355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (291364392972367846115358495375987419614397454919107906774377690804626710949302616253908756453702592355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (97726670980397430061586584348388292362627567026194522571185483769515367311184074320206383389298331201 : Int) * 291364392972367846115358495375987419614397454919107906774377690804626710949302616253908756453702592355 = (97726670980397430061586584348388292362627567026194522571185483769515367311184074320206383389298331201 : Int) * 291364392972367846115358495375987419614397454919107906774377690804626710949302616253908756453702592355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082P07LogY ^ 2) * q11EdgeS002G038082P07LogH2)) = q11EdgeS002G038082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P07LogY ^ 2) 1 4 q11EdgeS002G038082P07LogH2 q11EdgeS002G038082P07LogH1 q11EdgeS002G038082P07LogH2_exact hBridge32
theorem q11EdgeS002G038082P07LogH0_exact : hsum (q11EdgeS002G038082P07LogY ^ 2) 0 6 = q11EdgeS002G038082P07LogH0 := by
  have hBridge1 : q11EdgeS002G038082P07LogY = N3.frac (-202695653571) (1996327601981) := rfl
  have hInt2 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202695653571 : Int) * (-202695653571 : Int) * (3985323894431209955124361 : Int) = (41085527976574845052041 : Int) * 1996327601981 * 1996327601981 := rfl
  have hBridge6 : (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) = N3.frac (41085527976574845052041) (3985323894431209955124361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P07LogY ^ 2) = (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) := pow_two q11EdgeS002G038082P07LogY
  have hBridge8 : (q11EdgeS002G038082P07LogY ^ 2) = N3.frac (41085527976574845052041) (3985323894431209955124361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P07LogH0 = N3.frac (388398876391281709784321351232821694285884054461257797786409362602192278108097547008385386071214286640769570813486505137297132) (387060492433074161899768238146366158847787261545950731136900336385247231498707507006605436275788044062194210554707267370953385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P07LogH1 = N3.frac (97726670980397430061586584348388292362627567026194522571185483769515367311184074320206383389298331201) (291364392972367846115358495375987419614397454919107906774377690804626710949302616253908756453702592355) := rfl
  have hInt19 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (291364392972367846115358495375987419614397454919107906774377690804626710949302616253908756453702592355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (387060492433074161899768238146366158847787261545950731136900336385247231498707507006605436275788044062194210554707267370953385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41085527976574845052041 : Int) * (97726670980397430061586584348388292362627567026194522571185483769515367311184074320206383389298331201 : Int) * (387060492433074161899768238146366158847787261545950731136900336385247231498707507006605436275788044062194210554707267370953385 : Int) = (1338383958207547884553113086455535438096792915307066649509026216945046609390040001779949795426242578575360258779237766343747 : Int) * 3985323894431209955124361 * 291364392972367846115358495375987419614397454919107906774377690804626710949302616253908756453702592355 := rfl
  have hBridge23 : ((q11EdgeS002G038082P07LogY ^ 2) * q11EdgeS002G038082P07LogH1) = N3.frac (1338383958207547884553113086455535438096792915307066649509026216945046609390040001779949795426242578575360258779237766343747) (387060492433074161899768238146366158847787261545950731136900336385247231498707507006605436275788044062194210554707267370953385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (387060492433074161899768238146366158847787261545950731136900336385247231498707507006605436275788044062194210554707267370953385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (387060492433074161899768238146366158847787261545950731136900336385247231498707507006605436275788044062194210554707267370953385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 387060492433074161899768238146366158847787261545950731136900336385247231498707507006605436275788044062194210554707267370953385 + (1338383958207547884553113086455535438096792915307066649509026216945046609390040001779949795426242578575360258779237766343747 : Int) * 1) * (387060492433074161899768238146366158847787261545950731136900336385247231498707507006605436275788044062194210554707267370953385 : Int) = (388398876391281709784321351232821694285884054461257797786409362602192278108097547008385386071214286640769570813486505137297132 : Int) * 1 * 387060492433074161899768238146366158847787261545950731136900336385247231498707507006605436275788044062194210554707267370953385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082P07LogY ^ 2) * q11EdgeS002G038082P07LogH1)) = N3.frac (388398876391281709784321351232821694285884054461257797786409362602192278108097547008385386071214286640769570813486505137297132) (387060492433074161899768238146366158847787261545950731136900336385247231498707507006605436275788044062194210554707267370953385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (387060492433074161899768238146366158847787261545950731136900336385247231498707507006605436275788044062194210554707267370953385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (387060492433074161899768238146366158847787261545950731136900336385247231498707507006605436275788044062194210554707267370953385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (388398876391281709784321351232821694285884054461257797786409362602192278108097547008385386071214286640769570813486505137297132 : Int) * 387060492433074161899768238146366158847787261545950731136900336385247231498707507006605436275788044062194210554707267370953385 = (388398876391281709784321351232821694285884054461257797786409362602192278108097547008385386071214286640769570813486505137297132 : Int) * 387060492433074161899768238146366158847787261545950731136900336385247231498707507006605436275788044062194210554707267370953385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082P07LogY ^ 2) * q11EdgeS002G038082P07LogH1)) = q11EdgeS002G038082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P07LogY ^ 2) 0 5 q11EdgeS002G038082P07LogH1 q11EdgeS002G038082P07LogH0 q11EdgeS002G038082P07LogH1_exact hBridge32
theorem q11EdgeS002G038082P07LogP0_exact : (q11EdgeS002G038082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G038082P07LogP0 := by
  have hBridge1 : q11EdgeS002G038082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G038082P07LogP1_exact : (q11EdgeS002G038082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G038082P07LogP1 := by
  have hBridge1 : q11EdgeS002G038082P07LogP1 = N3.frac (41085527976574845052041) (3985323894431209955124361) := rfl
  have hBridge2 : q11EdgeS002G038082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082P07LogY = N3.frac (-202695653571) (1996327601981) := rfl
  have hInt4 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202695653571 : Int) * (-202695653571 : Int) * (3985323894431209955124361 : Int) = (41085527976574845052041 : Int) * 1996327601981 * 1996327601981 := rfl
  have hBridge8 : (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) = N3.frac (41085527976574845052041) (3985323894431209955124361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P07LogY ^ 2) = (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) := pow_two q11EdgeS002G038082P07LogY
  have hBridge10 : (q11EdgeS002G038082P07LogY ^ 2) = N3.frac (41085527976574845052041) (3985323894431209955124361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (41085527976574845052041 : Int) * (3985323894431209955124361 : Int) = (41085527976574845052041 : Int) * 1 * 3985323894431209955124361 := rfl
  have hBridge15 : (q11EdgeS002G038082P07LogP0 * (q11EdgeS002G038082P07LogY ^ 2)) = N3.frac (41085527976574845052041) (3985323894431209955124361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41085527976574845052041 : Int) * 3985323894431209955124361 = (41085527976574845052041 : Int) * 3985323894431209955124361 := rfl
  have hBridge19 : (q11EdgeS002G038082P07LogP0 * (q11EdgeS002G038082P07LogY ^ 2)) = q11EdgeS002G038082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P07LogY ^ 2) 0 q11EdgeS002G038082P07LogP0 q11EdgeS002G038082P07LogP1 q11EdgeS002G038082P07LogP0_exact hBridge19
theorem q11EdgeS002G038082P07LogP2_exact : (q11EdgeS002G038082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G038082P07LogP2 := by
  have hBridge1 : q11EdgeS002G038082P07LogP2 = N3.frac (1688020609113914281511321809631888019998265681) (15882806543524345911161509294961821427442975658321) := rfl
  have hBridge2 : q11EdgeS002G038082P07LogP1 = N3.frac (41085527976574845052041) (3985323894431209955124361) := rfl
  have hBridge3 : q11EdgeS002G038082P07LogY = N3.frac (-202695653571) (1996327601981) := rfl
  have hInt4 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202695653571 : Int) * (-202695653571 : Int) * (3985323894431209955124361 : Int) = (41085527976574845052041 : Int) * 1996327601981 * 1996327601981 := rfl
  have hBridge8 : (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) = N3.frac (41085527976574845052041) (3985323894431209955124361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P07LogY ^ 2) = (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) := pow_two q11EdgeS002G038082P07LogY
  have hBridge10 : (q11EdgeS002G038082P07LogY ^ 2) = N3.frac (41085527976574845052041) (3985323894431209955124361) := hBridge9.trans hBridge8
  have hInt11 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15882806543524345911161509294961821427442975658321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41085527976574845052041 : Int) * (41085527976574845052041 : Int) * (15882806543524345911161509294961821427442975658321 : Int) = (1688020609113914281511321809631888019998265681 : Int) * 3985323894431209955124361 * 3985323894431209955124361 := rfl
  have hBridge15 : (q11EdgeS002G038082P07LogP1 * (q11EdgeS002G038082P07LogY ^ 2)) = N3.frac (1688020609113914281511321809631888019998265681) (15882806543524345911161509294961821427442975658321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15882806543524345911161509294961821427442975658321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15882806543524345911161509294961821427442975658321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1688020609113914281511321809631888019998265681 : Int) * 15882806543524345911161509294961821427442975658321 = (1688020609113914281511321809631888019998265681 : Int) * 15882806543524345911161509294961821427442975658321 := rfl
  have hBridge19 : (q11EdgeS002G038082P07LogP1 * (q11EdgeS002G038082P07LogY ^ 2)) = q11EdgeS002G038082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P07LogY ^ 2) 1 q11EdgeS002G038082P07LogP1 q11EdgeS002G038082P07LogP2 q11EdgeS002G038082P07LogP1_exact hBridge19
theorem q11EdgeS002G038082P07LogP3_exact : (q11EdgeS002G038082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G038082P07LogP3 := by
  have hBridge1 : q11EdgeS002G038082P07LogP3 = N3.frac (69353217960784636078791720344422470417126533072115179140124189304921) (63298128428535951027355204732630060355220203415443529595202929681399457881) := rfl
  have hBridge2 : q11EdgeS002G038082P07LogP2 = N3.frac (1688020609113914281511321809631888019998265681) (15882806543524345911161509294961821427442975658321) := rfl
  have hBridge3 : q11EdgeS002G038082P07LogY = N3.frac (-202695653571) (1996327601981) := rfl
  have hInt4 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202695653571 : Int) * (-202695653571 : Int) * (3985323894431209955124361 : Int) = (41085527976574845052041 : Int) * 1996327601981 * 1996327601981 := rfl
  have hBridge8 : (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) = N3.frac (41085527976574845052041) (3985323894431209955124361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P07LogY ^ 2) = (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) := pow_two q11EdgeS002G038082P07LogY
  have hBridge10 : (q11EdgeS002G038082P07LogY ^ 2) = N3.frac (41085527976574845052041) (3985323894431209955124361) := hBridge9.trans hBridge8
  have hInt11 : (15882806543524345911161509294961821427442975658321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63298128428535951027355204732630060355220203415443529595202929681399457881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1688020609113914281511321809631888019998265681 : Int) * (41085527976574845052041 : Int) * (63298128428535951027355204732630060355220203415443529595202929681399457881 : Int) = (69353217960784636078791720344422470417126533072115179140124189304921 : Int) * 15882806543524345911161509294961821427442975658321 * 3985323894431209955124361 := rfl
  have hBridge15 : (q11EdgeS002G038082P07LogP2 * (q11EdgeS002G038082P07LogY ^ 2)) = N3.frac (69353217960784636078791720344422470417126533072115179140124189304921) (63298128428535951027355204732630060355220203415443529595202929681399457881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63298128428535951027355204732630060355220203415443529595202929681399457881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63298128428535951027355204732630060355220203415443529595202929681399457881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69353217960784636078791720344422470417126533072115179140124189304921 : Int) * 63298128428535951027355204732630060355220203415443529595202929681399457881 = (69353217960784636078791720344422470417126533072115179140124189304921 : Int) * 63298128428535951027355204732630060355220203415443529595202929681399457881 := rfl
  have hBridge19 : (q11EdgeS002G038082P07LogP2 * (q11EdgeS002G038082P07LogY ^ 2)) = q11EdgeS002G038082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P07LogY ^ 2) 2 q11EdgeS002G038082P07LogP2 q11EdgeS002G038082P07LogP3 q11EdgeS002G038082P07LogP2_exact hBridge19
theorem q11EdgeS002G038082P07LogP4_exact : (q11EdgeS002G038082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G038082P07LogP4 := by
  have hBridge1 : q11EdgeS002G038082P07LogP4 = N3.frac (2849413576793310190714054226511844036543674017517300302937345961560402467202086247862393761) (252263543699019780186457571754101662003807320276283901969158173856819663159569364721998923336539041) := rfl
  have hBridge2 : q11EdgeS002G038082P07LogP3 = N3.frac (69353217960784636078791720344422470417126533072115179140124189304921) (63298128428535951027355204732630060355220203415443529595202929681399457881) := rfl
  have hBridge3 : q11EdgeS002G038082P07LogY = N3.frac (-202695653571) (1996327601981) := rfl
  have hInt4 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202695653571 : Int) * (-202695653571 : Int) * (3985323894431209955124361 : Int) = (41085527976574845052041 : Int) * 1996327601981 * 1996327601981 := rfl
  have hBridge8 : (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) = N3.frac (41085527976574845052041) (3985323894431209955124361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P07LogY ^ 2) = (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) := pow_two q11EdgeS002G038082P07LogY
  have hBridge10 : (q11EdgeS002G038082P07LogY ^ 2) = N3.frac (41085527976574845052041) (3985323894431209955124361) := hBridge9.trans hBridge8
  have hInt11 : (63298128428535951027355204732630060355220203415443529595202929681399457881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (252263543699019780186457571754101662003807320276283901969158173856819663159569364721998923336539041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69353217960784636078791720344422470417126533072115179140124189304921 : Int) * (41085527976574845052041 : Int) * (252263543699019780186457571754101662003807320276283901969158173856819663159569364721998923336539041 : Int) = (2849413576793310190714054226511844036543674017517300302937345961560402467202086247862393761 : Int) * 63298128428535951027355204732630060355220203415443529595202929681399457881 * 3985323894431209955124361 := rfl
  have hBridge15 : (q11EdgeS002G038082P07LogP3 * (q11EdgeS002G038082P07LogY ^ 2)) = N3.frac (2849413576793310190714054226511844036543674017517300302937345961560402467202086247862393761) (252263543699019780186457571754101662003807320276283901969158173856819663159569364721998923336539041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (252263543699019780186457571754101662003807320276283901969158173856819663159569364721998923336539041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (252263543699019780186457571754101662003807320276283901969158173856819663159569364721998923336539041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2849413576793310190714054226511844036543674017517300302937345961560402467202086247862393761 : Int) * 252263543699019780186457571754101662003807320276283901969158173856819663159569364721998923336539041 = (2849413576793310190714054226511844036543674017517300302937345961560402467202086247862393761 : Int) * 252263543699019780186457571754101662003807320276283901969158173856819663159569364721998923336539041 := rfl
  have hBridge19 : (q11EdgeS002G038082P07LogP3 * (q11EdgeS002G038082P07LogY ^ 2)) = q11EdgeS002G038082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P07LogY ^ 2) 3 q11EdgeS002G038082P07LogP3 q11EdgeS002G038082P07LogP4 q11EdgeS002G038082P07LogP3_exact hBridge19
theorem q11EdgeS002G038082P07LogP5_exact : (q11EdgeS002G038082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G038082P07LogP5 := by
  have hBridge1 : q11EdgeS002G038082P07LogP5 = N3.frac (117069661226173741506066252686215085195553182179621179456694674517140379884486347723938937130709585902548878716201) (1005351928397595225713683735445106906098148731288183717238702172429213588308331187030143990326722192369335611830408486677801) := rfl
  have hBridge2 : q11EdgeS002G038082P07LogP4 = N3.frac (2849413576793310190714054226511844036543674017517300302937345961560402467202086247862393761) (252263543699019780186457571754101662003807320276283901969158173856819663159569364721998923336539041) := rfl
  have hBridge3 : q11EdgeS002G038082P07LogY = N3.frac (-202695653571) (1996327601981) := rfl
  have hInt4 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202695653571 : Int) * (-202695653571 : Int) * (3985323894431209955124361 : Int) = (41085527976574845052041 : Int) * 1996327601981 * 1996327601981 := rfl
  have hBridge8 : (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) = N3.frac (41085527976574845052041) (3985323894431209955124361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P07LogY ^ 2) = (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) := pow_two q11EdgeS002G038082P07LogY
  have hBridge10 : (q11EdgeS002G038082P07LogY ^ 2) = N3.frac (41085527976574845052041) (3985323894431209955124361) := hBridge9.trans hBridge8
  have hInt11 : (252263543699019780186457571754101662003807320276283901969158173856819663159569364721998923336539041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1005351928397595225713683735445106906098148731288183717238702172429213588308331187030143990326722192369335611830408486677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2849413576793310190714054226511844036543674017517300302937345961560402467202086247862393761 : Int) * (41085527976574845052041 : Int) * (1005351928397595225713683735445106906098148731288183717238702172429213588308331187030143990326722192369335611830408486677801 : Int) = (117069661226173741506066252686215085195553182179621179456694674517140379884486347723938937130709585902548878716201 : Int) * 252263543699019780186457571754101662003807320276283901969158173856819663159569364721998923336539041 * 3985323894431209955124361 := rfl
  have hBridge15 : (q11EdgeS002G038082P07LogP4 * (q11EdgeS002G038082P07LogY ^ 2)) = N3.frac (117069661226173741506066252686215085195553182179621179456694674517140379884486347723938937130709585902548878716201) (1005351928397595225713683735445106906098148731288183717238702172429213588308331187030143990326722192369335611830408486677801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1005351928397595225713683735445106906098148731288183717238702172429213588308331187030143990326722192369335611830408486677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1005351928397595225713683735445106906098148731288183717238702172429213588308331187030143990326722192369335611830408486677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (117069661226173741506066252686215085195553182179621179456694674517140379884486347723938937130709585902548878716201 : Int) * 1005351928397595225713683735445106906098148731288183717238702172429213588308331187030143990326722192369335611830408486677801 = (117069661226173741506066252686215085195553182179621179456694674517140379884486347723938937130709585902548878716201 : Int) * 1005351928397595225713683735445106906098148731288183717238702172429213588308331187030143990326722192369335611830408486677801 := rfl
  have hBridge19 : (q11EdgeS002G038082P07LogP4 * (q11EdgeS002G038082P07LogY ^ 2)) = q11EdgeS002G038082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P07LogY ^ 2) 4 q11EdgeS002G038082P07LogP4 q11EdgeS002G038082P07LogP5 q11EdgeS002G038082P07LogP4_exact hBridge19
theorem q11EdgeS002G038082P07LogP6_exact : (q11EdgeS002G038082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G038082P07LogP6 := by
  have hBridge1 : q11EdgeS002G038082P07LogP6 = N3.frac (4809868841516100635584059482756337369097724863929207643321973021078634819541984606023157190525395560546956145329315420079336761114816241) (4006653062555431145105583824184225024567862324941044848124496136445816240405796991901909191249568168412139735382940068859951861871888098520693010161) := rfl
  have hBridge2 : q11EdgeS002G038082P07LogP5 = N3.frac (117069661226173741506066252686215085195553182179621179456694674517140379884486347723938937130709585902548878716201) (1005351928397595225713683735445106906098148731288183717238702172429213588308331187030143990326722192369335611830408486677801) := rfl
  have hBridge3 : q11EdgeS002G038082P07LogY = N3.frac (-202695653571) (1996327601981) := rfl
  have hInt4 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202695653571 : Int) * (-202695653571 : Int) * (3985323894431209955124361 : Int) = (41085527976574845052041 : Int) * 1996327601981 * 1996327601981 := rfl
  have hBridge8 : (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) = N3.frac (41085527976574845052041) (3985323894431209955124361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P07LogY ^ 2) = (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) := pow_two q11EdgeS002G038082P07LogY
  have hBridge10 : (q11EdgeS002G038082P07LogY ^ 2) = N3.frac (41085527976574845052041) (3985323894431209955124361) := hBridge9.trans hBridge8
  have hInt11 : (1005351928397595225713683735445106906098148731288183717238702172429213588308331187030143990326722192369335611830408486677801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4006653062555431145105583824184225024567862324941044848124496136445816240405796991901909191249568168412139735382940068859951861871888098520693010161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117069661226173741506066252686215085195553182179621179456694674517140379884486347723938937130709585902548878716201 : Int) * (41085527976574845052041 : Int) * (4006653062555431145105583824184225024567862324941044848124496136445816240405796991901909191249568168412139735382940068859951861871888098520693010161 : Int) = (4809868841516100635584059482756337369097724863929207643321973021078634819541984606023157190525395560546956145329315420079336761114816241 : Int) * 1005351928397595225713683735445106906098148731288183717238702172429213588308331187030143990326722192369335611830408486677801 * 3985323894431209955124361 := rfl
  have hBridge15 : (q11EdgeS002G038082P07LogP5 * (q11EdgeS002G038082P07LogY ^ 2)) = N3.frac (4809868841516100635584059482756337369097724863929207643321973021078634819541984606023157190525395560546956145329315420079336761114816241) (4006653062555431145105583824184225024567862324941044848124496136445816240405796991901909191249568168412139735382940068859951861871888098520693010161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4006653062555431145105583824184225024567862324941044848124496136445816240405796991901909191249568168412139735382940068859951861871888098520693010161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4006653062555431145105583824184225024567862324941044848124496136445816240405796991901909191249568168412139735382940068859951861871888098520693010161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4809868841516100635584059482756337369097724863929207643321973021078634819541984606023157190525395560546956145329315420079336761114816241 : Int) * 4006653062555431145105583824184225024567862324941044848124496136445816240405796991901909191249568168412139735382940068859951861871888098520693010161 = (4809868841516100635584059482756337369097724863929207643321973021078634819541984606023157190525395560546956145329315420079336761114816241 : Int) * 4006653062555431145105583824184225024567862324941044848124496136445816240405796991901909191249568168412139735382940068859951861871888098520693010161 := rfl
  have hBridge19 : (q11EdgeS002G038082P07LogP5 * (q11EdgeS002G038082P07LogY ^ 2)) = q11EdgeS002G038082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P07LogY ^ 2) 5 q11EdgeS002G038082P07LogP5 q11EdgeS002G038082P07LogP6 q11EdgeS002G038082P07LogP5_exact hBridge19
def q11EdgeS002G038082P07LogPositive : QI := ⟨((538075129193 : Rat) / 1099511627776), ((134518782299 : Rat) / 274877906944)⟩
theorem q11EdgeS002G038082P07LogPositive_exact : logPos q11EdgeS002G038082P07LogArgument q11EdgeS002G038082P07LogK = q11EdgeS002G038082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G038082P07LogArgument q11EdgeS002G038082P07LogK q11EdgeS002G038082P07LogDown q11EdgeS002G038082P07LogUp q11EdgeS002G038082P07LogY q11EdgeS002G038082P07LogH0 q11EdgeS002G038082P07LogP6 q11EdgeS002G038082P07LogPositive
    q11EdgeS002G038082P07LogDown_exact q11EdgeS002G038082P07LogUp_exact q11EdgeS002G038082P07LogY_exact q11EdgeS002G038082P07LogH0_exact q11EdgeS002G038082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P07LogDown = N3.frac (896815974205) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G038082P07LogUp = N3.frac (448407987103) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G038082P07LogY = N3.frac (-202695653571) (1996327601981) := rfl
  have hBridge7 : q11EdgeS002G038082P07LogH0 = N3.frac (388398876391281709784321351232821694285884054461257797786409362602192278108097547008385386071214286640769570813486505137297132) (387060492433074161899768238146366158847787261545950731136900336385247231498707507006605436275788044062194210554707267370953385) := rfl
  have hBridge8 : q11EdgeS002G038082P07LogP6 = N3.frac (4809868841516100635584059482756337369097724863929207643321973021078634819541984606023157190525395560546956145329315420079336761114816241) (4006653062555431145105583824184225024567862324941044848124496136445816240405796991901909191249568168412139735382940068859951861871888098520693010161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (896815974205 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 896815974204 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G038082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1996327601981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1996327601980 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-202695653571 : Int) * 1 < (0 : Int) * 1996327601981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202695653570 rfl
  have hBridge16 : q11EdgeS002G038082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G038082P07LogY) = N3.frac (202695653571) (1996327601981) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-202695653571) (1996327601981))
  have hInt18 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (387060492433074161899768238146366158847787261545950731136900336385247231498707507006605436275788044062194210554707267370953385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (772699544680503937757295682138404482381773269830066677931301918357352847443633926163419386127482253373710534377780158882088777450784655685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-202695653571 : Int) * (388398876391281709784321351232821694285884054461257797786409362602192278108097547008385386071214286640769570813486505137297132 : Int) * (772699544680503937757295682138404482381773269830066677931301918357352847443633926163419386127482253373710534377780158882088777450784655685 : Int) = (-78726764096372888091111361736826639909784824538552007621036402814004889088530227678286571647149939780243322250448813299993091259163858372 : Int) * 1996327601981 * 387060492433074161899768238146366158847787261545950731136900336385247231498707507006605436275788044062194210554707267370953385 := rfl
  have hBridge22 : (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogH0) = N3.frac (-78726764096372888091111361736826639909784824538552007621036402814004889088530227678286571647149939780243322250448813299993091259163858372) (772699544680503937757295682138404482381773269830066677931301918357352847443633926163419386127482253373710534377780158882088777450784655685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (772699544680503937757295682138404482381773269830066677931301918357352847443633926163419386127482253373710534377780158882088777450784655685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (772699544680503937757295682138404482381773269830066677931301918357352847443633926163419386127482253373710534377780158882088777450784655685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78726764096372888091111361736826639909784824538552007621036402814004889088530227678286571647149939780243322250448813299993091259163858372 : Int) * (772699544680503937757295682138404482381773269830066677931301918357352847443633926163419386127482253373710534377780158882088777450784655685 : Int) = (-157453528192745776182222723473653279819569649077104015242072805628009778177060455356573143294299879560486644500897626599986182518327716744 : Int) * 1 * 772699544680503937757295682138404482381773269830066677931301918357352847443633926163419386127482253373710534377780158882088777450784655685 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogH0)) = N3.frac (-157453528192745776182222723473653279819569649077104015242072805628009778177060455356573143294299879560486644500897626599986182518327716744) (772699544680503937757295682138404482381773269830066677931301918357352847443633926163419386127482253373710534377780158882088777450784655685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4006653062555431145105583824184225024567862324941044848124496136445816240405796991901909191249568168412139735382940068859951861871888098520693010161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7998592100341113441796191000786677456864451405948911468856949717414775711549489707174641652142873530547997270426108644404626712937802513556588950480977596728941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (202695653571 : Int) * (4809868841516100635584059482756337369097724863929207643321973021078634819541984606023157190525395560546956145329315420079336761114816241 : Int) * (7998592100341113441796191000786677456864451405948911468856949717414775711549489707174641652142873530547997270426108644404626712937802513556588950480977596728941 : Int) = (974939508421894636849119436166636007571433999863267786339315975092763244131500212592284789894413222018367178112200448098989581466373976541060446611 : Int) * 1996327601981 * 4006653062555431145105583824184225024567862324941044848124496136445816240405796991901909191249568168412139735382940068859951861871888098520693010161 := rfl
  have hBridge32 : ((-q11EdgeS002G038082P07LogY) * q11EdgeS002G038082P07LogP6) = N3.frac (974939508421894636849119436166636007571433999863267786339315975092763244131500212592284789894413222018367178112200448098989581466373976541060446611) (7998592100341113441796191000786677456864451405948911468856949717414775711549489707174641652142873530547997270426108644404626712937802513556588950480977596728941) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1996327601981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-202695653571 : Int) * (-202695653571 : Int) * (3985323894431209955124361 : Int) = (41085527976574845052041 : Int) * 1996327601981 * 1996327601981 := rfl
  have hBridge37 : (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) = N3.frac (41085527976574845052041) (3985323894431209955124361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G038082P07LogY ^ 2) = (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogY) := pow_two q11EdgeS002G038082P07LogY
  have hBridge39 : (q11EdgeS002G038082P07LogY ^ 2) = N3.frac (41085527976574845052041) (3985323894431209955124361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3985323894431209955124361 - (41085527976574845052041 : Int) * 1) * (3985323894431209955124361 : Int) = (3944238366454635110072320 : Int) * 1 * 3985323894431209955124361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G038082P07LogY ^ 2)) = N3.frac (3944238366454635110072320) (3985323894431209955124361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7998592100341113441796191000786677456864451405948911468856949717414775711549489707174641652142873530547997270426108644404626712937802513556588950480977596728941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3985323894431209955124361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7916132960703561522246893713157016109004382781250387678246515394849904522935386597077723156520377472387171126653368096221552821233240221333331617191955445841920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3944238366454635110072320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (974939508421894636849119436166636007571433999863267786339315975092763244131500212592284789894413222018367178112200448098989581466373976541060446611 : Int) * 3985323894431209955124361 * (7916132960703561522246893713157016109004382781250387678246515394849904522935386597077723156520377472387171126653368096221552821233240221333331617191955445841920 : Int) = (974939508421894636849119436166636007571433999863267786339315975092763244131500212592284789894413222018367178112200448098989581466373976541060446611 : Int) * 7998592100341113441796191000786677456864451405948911468856949717414775711549489707174641652142873530547997270426108644404626712937802513556588950480977596728941 * (3944238366454635110072320 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G038082P07LogY) * q11EdgeS002G038082P07LogP6) / ((1 : Rat) - (q11EdgeS002G038082P07LogY ^ 2))) = N3.frac (974939508421894636849119436166636007571433999863267786339315975092763244131500212592284789894413222018367178112200448098989581466373976541060446611) (7916132960703561522246893713157016109004382781250387678246515394849904522935386597077723156520377472387171126653368096221552821233240221333331617191955445841920) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7916132960703561522246893713157016109004382781250387678246515394849904522935386597077723156520377472387171126653368096221552821233240221333331617191955445841920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3958066480351780761123446856578508054502191390625193839123257697424952261467693298538861578260188736193585563326684048110776410616620110666665808595977722920960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (974939508421894636849119436166636007571433999863267786339315975092763244131500212592284789894413222018367178112200448098989581466373976541060446611 : Int) * (3958066480351780761123446856578508054502191390625193839123257697424952261467693298538861578260188736193585563326684048110776410616620110666665808595977722920960 : Int) = (974939508421894636849119436166636007571433999863267786339315975092763244131500212592284789894413222018367178112200448098989581466373976541060446611 : Int) * 1 * 7916132960703561522246893713157016109004382781250387678246515394849904522935386597077723156520377472387171126653368096221552821233240221333331617191955445841920 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G038082P07LogY) * q11EdgeS002G038082P07LogP6) / ((1 : Rat) - (q11EdgeS002G038082P07LogY ^ 2)))) = N3.frac (974939508421894636849119436166636007571433999863267786339315975092763244131500212592284789894413222018367178112200448098989581466373976541060446611) (3958066480351780761123446856578508054502191390625193839123257697424952261467693298538861578260188736193585563326684048110776410616620110666665808595977722920960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G038082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G038082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G038082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G038082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((448407987103 : Int) * 1099511627776 - (896815974205 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G038082P07LogUp - q11EdgeS002G038082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (896815974205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (896815974205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (896815974205 : Int) = (1 : Int) * 1099511627776 * (896815974205 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G038082P07LogUp - q11EdgeS002G038082P07LogDown) / q11EdgeS002G038082P07LogDown) = N3.frac (1) (896815974205) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (772699544680503937757295682138404482381773269830066677931301918357352847443633926163419386127482253373710534377780158882088777450784655685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3958066480351780761123446856578508054502191390625193839123257697424952261467693298538861578260188736193585563326684048110776410616620110666665808595977722920960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (60954223797417423721301081591309024039333747415627985122498168540344264826602476797498468305206906537381217675230934340905956723495949704266653452378056932982784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-157453528192745776182222723473653279819569649077104015242072805628009778177060455356573143294299879560486644500897626599986182518327716744 : Int) * 3958066480351780761123446856578508054502191390625193839123257697424952261467693298538861578260188736193585563326684048110776410616620110666665808595977722920960 - (974939508421894636849119436166636007571433999863267786339315975092763244131500212592284789894413222018367178112200448098989581466373976541060446611 : Int) * 772699544680503937757295682138404482381773269830066677931301918357352847443633926163419386127482253373710534377780158882088777450784655685) * (60954223797417423721301081591309024039333747415627985122498168540344264826602476797498468305206906537381217675230934340905956723495949704266653452378056932982784 : Int) = (-12420684936644502776900816965354109217527415311182911720554178259820315472138767334048568079714800114318129937840196951343298244040629219280110150072387177176331 : Int) * 772699544680503937757295682138404482381773269830066677931301918357352847443633926163419386127482253373710534377780158882088777450784655685 * 3958066480351780761123446856578508054502191390625193839123257697424952261467693298538861578260188736193585563326684048110776410616620110666665808595977722920960 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082P07LogY) * q11EdgeS002G038082P07LogP6) / ((1 : Rat) - (q11EdgeS002G038082P07LogY ^ 2))))) = N3.frac (-12420684936644502776900816965354109217527415311182911720554178259820315472138767334048568079714800114318129937840196951343298244040629219280110150072387177176331) (60954223797417423721301081591309024039333747415627985122498168540344264826602476797498468305206906537381217675230934340905956723495949704266653452378056932982784) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G038082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (60954223797417423721301081591309024039333747415627985122498168540344264826602476797498468305206906537381217675230934340905956723495949704266653452378056932982784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (29065238856037818775797406001715194720904229839147560654877743024990208066273916624783739235499814289751633489242045565083483087299322940953566290082004992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12420684936644502776900816965354109217527415311182911720554178259820315472138767334048568079714800114318129937840196951343298244040629219280110150072387177176331 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 60954223797417423721301081591309024039333747415627985122498168540344264826602476797498468305206906537381217675230934340905956723495949704266653452378056932982784) * (29065238856037818775797406001715194720904229839147560654877743024990208066273916624783739235499814289751633489242045565083483087299322940953566290082004992000000000000000000000 : Int) = (14223844257238057834101723538275996689487111564903707729035052323277252937761694457619781495853705194155633235927394411021346688509571531911137451926511856206453839277938375289 : Int) * 60954223797417423721301081591309024039333747415627985122498168540344264826602476797498468305206906537381217675230934340905956723495949704266653452378056932982784 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082P07LogY) * q11EdgeS002G038082P07LogP6) / ((1 : Rat) - (q11EdgeS002G038082P07LogY ^ 2))))) + ((q11EdgeS002G038082P07LogK : Rat) * L2.lo)) = N3.frac (14223844257238057834101723538275996689487111564903707729035052323277252937761694457619781495853705194155633235927394411021346688509571531911137451926511856206453839277938375289) (29065238856037818775797406001715194720904229839147560654877743024990208066273916624783739235499814289751633489242045565083483087299322940953566290082004992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (772699544680503937757295682138404482381773269830066677931301918357352847443633926163419386127482253373710534377780158882088777450784655685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3958066480351780761123446856578508054502191390625193839123257697424952261467693298538861578260188736193585563326684048110776410616620110666665808595977722920960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (304771118987087118606505407956545120196668737078139925612490842701721324133012383987492341526034532686906088376154671704529783617479748521333267261890284664913920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-157453528192745776182222723473653279819569649077104015242072805628009778177060455356573143294299879560486644500897626599986182518327716744 : Int) * 3958066480351780761123446856578508054502191390625193839123257697424952261467693298538861578260188736193585563326684048110776410616620110666665808595977722920960 + (974939508421894636849119436166636007571433999863267786339315975092763244131500212592284789894413222018367178112200448098989581466373976541060446611 : Int) * 772699544680503937757295682138404482381773269830066677931301918357352847443633926163419386127482253373710534377780158882088777450784655685) * (304771118987087118606505407956545120196668737078139925612490842701721324133012383987492341526034532686906088376154671704529783617479748521333267261890284664913920 : Int) = (-62103424683072373200207113052695781694467414610748557766791948060005322700529551130646589365834788713946910053010156211287212351195901700854729157974612577103561 : Int) * 772699544680503937757295682138404482381773269830066677931301918357352847443633926163419386127482253373710534377780158882088777450784655685 * 3958066480351780761123446856578508054502191390625193839123257697424952261467693298538861578260188736193585563326684048110776410616620110666665808595977722920960 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P07LogY) * q11EdgeS002G038082P07LogP6) / ((1 : Rat) - (q11EdgeS002G038082P07LogY ^ 2))))) = N3.frac (-62103424683072373200207113052695781694467414610748557766791948060005322700529551130646589365834788713946910053010156211287212351195901700854729157974612577103561) (304771118987087118606505407956545120196668737078139925612490842701721324133012383987492341526034532686906088376154671704529783617479748521333267261890284664913920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (304771118987087118606505407956545120196668737078139925612490842701721324133012383987492341526034532686906088376154671704529783617479748521333267261890284664913920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (896815974205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (304771118987087118606505407956545120196668737078139925612490842701721324133012383987492341526034532686906088376154671704529783617479748521333267261890284664913920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-62103424683072373200207113052695781694467414610748557766791948060005322700529551130646589365834788713946910053010156211287212351195901700854729157974612577103561 : Int) * 896815974205 + (1 : Int) * 304771118987087118606505407956545120196668737078139925612490842701721324133012383987492341526034532686906088376154671704529783617479748521333267261890284664913920) * (304771118987087118606505407956545120196668737078139925612490842701721324133012383987492341526034532686906088376154671704529783617479748521333267261890284664913920 : Int) = (-62103424682732536346545739082113580909552321250369726470238258986421777697107149336506133950408949096416036978827963836367711603268733166396387541774349360180937 : Int) * 304771118987087118606505407956545120196668737078139925612490842701721324133012383987492341526034532686906088376154671704529783617479748521333267261890284664913920 * 896815974205 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P07LogY) * q11EdgeS002G038082P07LogP6) / ((1 : Rat) - (q11EdgeS002G038082P07LogY ^ 2))))) + ((q11EdgeS002G038082P07LogUp - q11EdgeS002G038082P07LogDown) / q11EdgeS002G038082P07LogDown)) = N3.frac (-62103424682732536346545739082113580909552321250369726470238258986421777697107149336506133950408949096416036978827963836367711603268733166396387541774349360180937) (304771118987087118606505407956545120196668737078139925612490842701721324133012383987492341526034532686906088376154671704529783617479748521333267261890284664913920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G038082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (304771118987087118606505407956545120196668737078139925612490842701721324133012383987492341526034532686906088376154671704529783617479748521333267261890284664913920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (29065238856037818775797406001715194720904229839147560654877743024990208066273916624783739235499814289751633489242045565083483087299322940953566290082004992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-62103424682732536346545739082113580909552321250369726470238258986421777697107149336506133950408949096416036978827963836367711603268733166396387541774349360180937 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 304771118987087118606505407956545120196668737078139925612490842701721324133012383987492341526034532686906088376154671704529783617479748521333267261890284664913920) * (29065238856037818775797406001715194720904229839147560654877743024990208066273916624783739235499814289751633489242045565083483087299322940953566290082004992000000000000000000000 : Int) = (14223844257284785733487473056064316496224177901869399987176503305347979293237995476948702601457692302306316167054852549776733585149449576202509082805443500095122974110500849031 : Int) * 304771118987087118606505407956545120196668737078139925612490842701721324133012383987492341526034532686906088376154671704529783617479748521333267261890284664913920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P07LogY) * q11EdgeS002G038082P07LogP6) / ((1 : Rat) - (q11EdgeS002G038082P07LogY ^ 2))))) + ((q11EdgeS002G038082P07LogUp - q11EdgeS002G038082P07LogDown) / q11EdgeS002G038082P07LogDown)) + ((q11EdgeS002G038082P07LogK : Rat) * L2.hi)) = N3.frac (14223844257284785733487473056064316496224177901869399987176503305347979293237995476948702601457692302306316167054852549776733585149449576202509082805443500095122974110500849031) (29065238856037818775797406001715194720904229839147560654877743024990208066273916624783739235499814289751633489242045565083483087299322940953566290082004992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (29065238856037818775797406001715194720904229839147560654877743024990208066273916624783739235499814289751633489242045565083483087299322940953566290082004992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (538075129193 : Int) * 29065238856037818775797406001715194720904229839147560654877743024990208066273916624783739235499814289751633489242045565083483087299322940953566290082004992000000000000000000000 ≤ (14223844257238057834101723538275996689487111564903707729035052323277252937761694457619781495853705194155633235927394411021346688509571531911137451926511856206453839277938375289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20173773228904674369798381765066214820301049484937453936042119731750297070862404176365966901268695507876630732557840137772541492905775801431447512450377685090707499425164427264 rfl
  have hInt115 : (14223844257238057834101723538275996689487111564903707729035052323277252937761694457619781495853705194155633235927394411021346688509571531911137451926511856206453839277938375289 : Int) * 1099511627776 < ((538075129193 : Int)+1) * 29065238856037818775797406001715194720904229839147560654877743024990208066273916624783739235499814289751633489242045565083483087299322940953566290082004992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8891465627133144405999024236648979900603180354210106718835623293239910995411512448417772334231118781875002756684205427310941594393547139522118777631627306909292500574835572735 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082P07LogY) * q11EdgeS002G038082P07LogP6) / ((1 : Rat) - (q11EdgeS002G038082P07LogY ^ 2))))) + ((q11EdgeS002G038082P07LogK : Rat) * L2.lo))) = N3.frac (538075129193) 1099511627776 := root129_rdn_cert (538075129193 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (29065238856037818775797406001715194720904229839147560654877743024990208066273916624783739235499814289751633489242045565083483087299322940953566290082004992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((538075129196 : Int)-1) * 29065238856037818775797406001715194720904229839147560654877743024990208066273916624783739235499814289751633489242045565083483087299322940953566290082004992000000000000000000000 < (14223844257284785733487473056064316496224177901869399987176503305347979293237995476948702601457692302306316167054852549776733585149449576202509082805443500095122974110500849031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13421164233007639659446147867169364770534605222430290381384759950181626492024654903319949348745413618383760826308466420778948671236576218966272288152530663131094212704842285055 rfl
  have hInt119 : (14223844257284785733487473056064316496224177901869399987176503305347979293237995476948702601457692302306316167054852549776733585149449576202509082805443500095122974110500849031 : Int) * 1099511627776 ≤ (538075129196 : Int) * 29065238856037818775797406001715194720904229839147560654877743024990208066273916624783739235499814289751633489242045565083483087299322940953566290082004992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15644074623030179116351258134545829950369624616717270273492983074808581574249261721463789886754400671367872662933579144304534416062746721987294001929474328868905787295157714944 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P07LogY) * q11EdgeS002G038082P07LogP6) / ((1 : Rat) - (q11EdgeS002G038082P07LogY ^ 2))))) + ((q11EdgeS002G038082P07LogUp - q11EdgeS002G038082P07LogDown) / q11EdgeS002G038082P07LogDown)) + ((q11EdgeS002G038082P07LogK : Rat) * L2.hi))) = N3.frac (538075129196) 1099511627776 := root129_rup_cert (538075129196 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G038082P07LogPositive.lo = N3.frac (538075129193) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G038082P07LogPositive.hi = N3.frac (134518782299) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (538075129193 : Int) * 1099511627776 = (538075129193 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082P07LogY) * q11EdgeS002G038082P07LogP6) / ((1 : Rat) - (q11EdgeS002G038082P07LogY ^ 2))))) + ((q11EdgeS002G038082P07LogK : Rat) * L2.lo))) = q11EdgeS002G038082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (538075129196 : Int) * 274877906944 = (134518782299 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G038082P07LogY * q11EdgeS002G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P07LogY) * q11EdgeS002G038082P07LogP6) / ((1 : Rat) - (q11EdgeS002G038082P07LogY ^ 2))))) + ((q11EdgeS002G038082P07LogUp - q11EdgeS002G038082P07LogDown) / q11EdgeS002G038082P07LogDown)) + ((q11EdgeS002G038082P07LogK : Rat) * L2.hi))) = q11EdgeS002G038082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G038082P07LogValue : QI := ⟨((538075129193 : Rat) / 1099511627776), ((134518782299 : Rat) / 274877906944)⟩
theorem q11EdgeS002G038082P07LogValue_exact : logI q11EdgeS002G038082P07LogArgument = q11EdgeS002G038082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G038082P07LogArgument q11EdgeS002G038082P07LogK q11EdgeS002G038082P07LogPositive q11EdgeS002G038082P07LogValue q11EdgeS002G038082P07LogK_exact q11EdgeS002G038082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P07LogArgument = N3.frac (40491009525029826505213076631165302035529) (24821332956625807792037445737695500390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24821332956625807792037445737695500390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24821332956625807792037445737695500390624 rfl
  have hInt7 : (0 : Int) * 24821332956625807792037445737695500390625 < (40491009525029826505213076631165302035529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40491009525029826505213076631165302035528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G038082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082P07LogPositive.lo = N3.frac (538075129193) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G038082P07LogPositive.hi = N3.frac (134518782299) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G038082P07LogValue.lo = N3.frac (538075129193) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G038082P07LogValue.hi = N3.frac (134518782299) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (538075129193 : Int) * 1099511627776 = (538075129193 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G038082P07LogPositive.lo = q11EdgeS002G038082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (134518782299 : Int) * 274877906944 = (134518782299 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G038082P07LogPositive.hi = q11EdgeS002G038082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G038082P07AtanMagnitude : Rat := ((198563699639696647523 : Rat) / 32610837315625000000)
def q11EdgeS002G038082P07AtanReduced : Rat := ((32610837315625000000 : Rat) / 198563699639696647523)
def q11EdgeS002G038082P07AtanRatio : Rat := ((-68120350377196647523 : Rat) / 826865635874411590092)
def q11EdgeS002G038082P07AtanDown : Rat := ((-45290984459 : Rat) / 549755813888)
def q11EdgeS002G038082P07AtanUp : Rat := ((-90581968917 : Rat) / 1099511627776)
def q11EdgeS002G038082P07AtanIndex : Nat := 1
theorem q11EdgeS002G038082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G038082P07AtanArgument = q11EdgeS002G038082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G038082P07AtanArgument = N3.frac (198563699639696647523) (32610837315625000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32610837315625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32610837315624999999 rfl
  have hInt5 : (0 : Int) * 32610837315625000000 ≤ (198563699639696647523 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198563699639696647523 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G038082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G038082P07AtanMagnitude = N3.frac (198563699639696647523) (32610837315625000000) := rfl
  have hInt8 : (32610837315625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32610837315625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (198563699639696647523 : Int) * 32610837315625000000 = (198563699639696647523 : Int) * 32610837315625000000 := rfl
  have hBridge11 : q11EdgeS002G038082P07AtanArgument = q11EdgeS002G038082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G038082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G038082P07AtanMagnitude = q11EdgeS002G038082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G038082P07AtanMagnitude = N3.frac (198563699639696647523) (32610837315625000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32610837315625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32610837315624999999 rfl
  have hInt5 : (1 : Int) * 32610837315625000000 < (198563699639696647523 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165952862324071647522 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G038082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (32610837315625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (198563699639696647523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (198563699639696647523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 32610837315625000000 * (198563699639696647523 : Int) = (32610837315625000000 : Int) * 1 * (198563699639696647523 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G038082P07AtanMagnitude) = N3.frac (32610837315625000000) (198563699639696647523) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G038082P07AtanReduced = N3.frac (32610837315625000000) (198563699639696647523) := rfl
  have hInt14 : (198563699639696647523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (198563699639696647523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (32610837315625000000 : Int) * 198563699639696647523 = (32610837315625000000 : Int) * 198563699639696647523 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G038082P07AtanMagnitude) = q11EdgeS002G038082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G038082P07AtanIndex_exact : atIdx q11EdgeS002G038082P07AtanReduced = q11EdgeS002G038082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G038082P07AtanReduced = N3.frac (32610837315625000000) (198563699639696647523) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (198563699639696647523 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198563699639696647522 rfl
  have hInt12 : (1 : Int) * 198563699639696647523 ≤ (32610837315625000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62322998885303352477 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G038082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (198563699639696647523 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198563699639696647522 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (32610837315625000000 : Int) * 8 < (3 : Int) * 198563699639696647523 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 334804400394089942568 rfl
  have hBridge25 : q11EdgeS002G038082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G038082P07AtanIndex]
theorem q11EdgeS002G038082P07AtanRatio_exact : (q11EdgeS002G038082P07AtanReduced - (q11EdgeS002G038082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G038082P07AtanReduced * ((q11EdgeS002G038082P07AtanIndex : Rat) / 4)) = q11EdgeS002G038082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G038082P07AtanReduced = N3.frac (32610837315625000000) (198563699639696647523) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G038082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G038082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G038082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G038082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (198563699639696647523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (794254798558786590092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((32610837315625000000 : Int) * 4 - (1 : Int) * 198563699639696647523) * (794254798558786590092 : Int) = (-68120350377196647523 : Int) * 198563699639696647523 * 4 := rfl
  have hBridge16 : (q11EdgeS002G038082P07AtanReduced - ((q11EdgeS002G038082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-68120350377196647523) (794254798558786590092) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (198563699639696647523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (198563699639696647523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32610837315625000000 : Int) * (1 : Int) * (198563699639696647523 : Int) = (8152709328906250000 : Int) * 198563699639696647523 * 4 := rfl
  have hBridge22 : (q11EdgeS002G038082P07AtanReduced * ((q11EdgeS002G038082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (8152709328906250000) (198563699639696647523) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (198563699639696647523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (198563699639696647523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 198563699639696647523 + (8152709328906250000 : Int) * 1) * (198563699639696647523 : Int) = (206716408968602897523 : Int) * 1 * 198563699639696647523 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G038082P07AtanReduced * ((q11EdgeS002G038082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (206716408968602897523) (198563699639696647523) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (794254798558786590092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (198563699639696647523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (826865635874411590092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (206716408968602897523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-68120350377196647523 : Int) * 198563699639696647523 * (826865635874411590092 : Int) = (-68120350377196647523 : Int) * 794254798558786590092 * (206716408968602897523 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082P07AtanReduced - ((q11EdgeS002G038082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082P07AtanReduced * ((q11EdgeS002G038082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-68120350377196647523) (826865635874411590092) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G038082P07AtanRatio = N3.frac (-68120350377196647523) (826865635874411590092) := rfl
  have hInt35 : (826865635874411590092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (826865635874411590092 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-68120350377196647523 : Int) * 826865635874411590092 = (-68120350377196647523 : Int) * 826865635874411590092 := rfl
  have hBridge38 : ((q11EdgeS002G038082P07AtanReduced - ((q11EdgeS002G038082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082P07AtanReduced * ((q11EdgeS002G038082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G038082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G038082P07AtanDown_exact : rdn q11EdgeS002G038082P07AtanRatio = q11EdgeS002G038082P07AtanDown := by
  have hBridge1 : q11EdgeS002G038082P07AtanRatio = N3.frac (-68120350377196647523) (826865635874411590092) := rfl
  have hInt2 : 0 < (826865635874411590092 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-90581968918 : Int) * 826865635874411590092 ≤ (-68120350377196647523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 235314895588652361608 rfl
  have hInt4 : (-68120350377196647523 : Int) * 1099511627776 < ((-90581968918 : Int)+1) * 826865635874411590092 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 591550740285759228483 rfl
  have hBridge5 : (rdn q11EdgeS002G038082P07AtanRatio) = N3.frac (-90581968918) 1099511627776 := root129_rdn_cert (-90581968918 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082P07AtanDown = N3.frac (-45290984459) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-90581968918 : Int) * 549755813888 = (-45290984459 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G038082P07AtanRatio) = q11EdgeS002G038082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G038082P07AtanUp_exact : rup q11EdgeS002G038082P07AtanRatio = q11EdgeS002G038082P07AtanUp := by
  have hBridge1 : q11EdgeS002G038082P07AtanRatio = N3.frac (-68120350377196647523) (826865635874411590092) := rfl
  have hInt2 : 0 < (826865635874411590092 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-90581968917 : Int)-1) * 826865635874411590092 < (-68120350377196647523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235314895588652361607 rfl
  have hInt4 : (-68120350377196647523 : Int) * 1099511627776 ≤ (-90581968917 : Int) * 826865635874411590092 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 591550740285759228484 rfl
  have hBridge5 : (rup q11EdgeS002G038082P07AtanRatio) = N3.frac (-90581968917) 1099511627776 := root129_rup_cert (-90581968917 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082P07AtanUp = N3.frac (-90581968917) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-90581968917 : Int) * 1099511627776 = (-90581968917 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G038082P07AtanRatio) = q11EdgeS002G038082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G038082P07AtanH0 : Rat := ((1245442991695711475467822067127864826823815035624651251070429797196224122977074126019147863155089389585053142338559226331 : Rat) / (495 * 2 ^ 390))
def q11EdgeS002G038082P07AtanH1 : Rat := ((1371131112915229728584003865631107646786007851214614574109592548916203313073991371292909719842829 : Rat) / (495 * 2 ^ 312))
def q11EdgeS002G038082P07AtanH2 : Rat := ((2719911287971789997736615981976954447143185534327801237419465242984777931 : Rat) / (495 * 2 ^ 234))
def q11EdgeS002G038082P07AtanH3 : Rat := ((8995569600928216723091010346395845894583790084879 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G038082P07AtanH4 : Rat := ((3306084544480841814737855 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G038082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082P07AtanP1 : Rat := ((2051273273265379522681 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G038082P07AtanP2 : Rat := ((4207722041612864373224491500884395393427761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G038082P07AtanP3 : Rat := ((8631187765290105768746841011535321924666328134400887418634547241 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G038082P07AtanP4 : Rat := ((17704924779474731544096288998544731794686797292484116629827237628979244164593125473121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G038082P07AtanP5 : Rat := ((36317639005310460282334752004271631503331583119342578977151485175742500516042365192204465433663793275357401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G038082P07AtanP6 : Rat := ((74497402239693609948611468399387984518041000550908659576205729880732305579715203641187246953208403472480227322489677677060712081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G038082P07AtanH6_exact : hsum (-q11EdgeS002G038082P07AtanDown ^ 2) 6 0 = q11EdgeS002G038082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G038082P07AtanDown = N3.frac (-45290984459) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45290984459 : Int) * (-45290984459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051273273265379522681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P07AtanDown ^ 2) = (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) := pow_two q11EdgeS002G038082P07AtanDown
  have hBridge8 : (q11EdgeS002G038082P07AtanDown ^ 2) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P07AtanDown ^ 2)) = N3.frac (-2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G038082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G038082P07AtanH5_exact : hsum (-q11EdgeS002G038082P07AtanDown ^ 2) 5 1 = q11EdgeS002G038082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G038082P07AtanDown = N3.frac (-45290984459) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45290984459 : Int) * (-45290984459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051273273265379522681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P07AtanDown ^ 2) = (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) := pow_two q11EdgeS002G038082P07AtanDown
  have hBridge8 : (q11EdgeS002G038082P07AtanDown ^ 2) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P07AtanDown ^ 2)) = N3.frac (-2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2051273273265379522681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P07AtanDown ^ 2)) * q11EdgeS002G038082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082P07AtanDown ^ 2)) * q11EdgeS002G038082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082P07AtanDown ^ 2)) * q11EdgeS002G038082P07AtanH6)) = q11EdgeS002G038082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P07AtanDown ^ 2) 5 0 q11EdgeS002G038082P07AtanH6 q11EdgeS002G038082P07AtanH5 q11EdgeS002G038082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_66d3a11d371530a5 : q11EdgeS002G038082P07AtanH4 = N3.frac (3306084544480841814737855) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G038082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P07AtanH4_exact : hsum (-q11EdgeS002G038082P07AtanDown ^ 2) 4 2 = q11EdgeS002G038082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G038082P07AtanDown = N3.frac (-45290984459) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45290984459 : Int) * (-45290984459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051273273265379522681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P07AtanDown ^ 2) = (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) := pow_two q11EdgeS002G038082P07AtanDown
  have hBridge8 : (q11EdgeS002G038082P07AtanDown ^ 2) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P07AtanDown ^ 2)) = N3.frac (-2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P07AtanH4 = N3.frac (3306084544480841814737855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_66d3a11d371530a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2051273273265379522681 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2051273273265379522681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P07AtanDown ^ 2)) * q11EdgeS002G038082P07AtanH5) = N3.frac (-2051273273265379522681) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2051273273265379522681 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3306084544480841814737855 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082P07AtanDown ^ 2)) * q11EdgeS002G038082P07AtanH5)) = N3.frac (3306084544480841814737855) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3306084544480841814737855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3306084544480841814737855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082P07AtanDown ^ 2)) * q11EdgeS002G038082P07AtanH5)) = q11EdgeS002G038082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P07AtanDown ^ 2) 4 1 q11EdgeS002G038082P07AtanH5 q11EdgeS002G038082P07AtanH4 q11EdgeS002G038082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_219d2aa6ef9a6d00 : q11EdgeS002G038082P07AtanH3 = N3.frac (8995569600928216723091010346395845894583790084879) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G038082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P07AtanH3_exact : hsum (-q11EdgeS002G038082P07AtanDown ^ 2) 3 3 = q11EdgeS002G038082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G038082P07AtanDown = N3.frac (-45290984459) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45290984459 : Int) * (-45290984459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051273273265379522681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P07AtanDown ^ 2) = (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) := pow_two q11EdgeS002G038082P07AtanDown
  have hBridge8 : (q11EdgeS002G038082P07AtanDown ^ 2) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P07AtanDown ^ 2)) = N3.frac (-2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P07AtanH3 = N3.frac (8995569600928216723091010346395845894583790084879) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_219d2aa6ef9a6d00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P07AtanH4 = N3.frac (3306084544480841814737855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_66d3a11d371530a5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2051273273265379522681 : Int) * (3306084544480841814737855 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6781682865249297613469936576593612791041789255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P07AtanDown ^ 2)) * q11EdgeS002G038082P07AtanH4) = N3.frac (-6781682865249297613469936576593612791041789255) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6781682865249297613469936576593612791041789255 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8995569600928216723091010346395845894583790084879 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082P07AtanDown ^ 2)) * q11EdgeS002G038082P07AtanH4)) = N3.frac (8995569600928216723091010346395845894583790084879) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8995569600928216723091010346395845894583790084879 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8995569600928216723091010346395845894583790084879 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082P07AtanDown ^ 2)) * q11EdgeS002G038082P07AtanH4)) = q11EdgeS002G038082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P07AtanDown ^ 2) 3 2 q11EdgeS002G038082P07AtanH4 q11EdgeS002G038082P07AtanH3 q11EdgeS002G038082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8a82c49bb0af2a22 : q11EdgeS002G038082P07AtanH2 = N3.frac (2719911287971789997736615981976954447143185534327801237419465242984777931) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G038082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P07AtanH2_exact : hsum (-q11EdgeS002G038082P07AtanDown ^ 2) 2 4 = q11EdgeS002G038082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G038082P07AtanDown = N3.frac (-45290984459) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45290984459 : Int) * (-45290984459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051273273265379522681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P07AtanDown ^ 2) = (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) := pow_two q11EdgeS002G038082P07AtanDown
  have hBridge8 : (q11EdgeS002G038082P07AtanDown ^ 2) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P07AtanDown ^ 2)) = N3.frac (-2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P07AtanH2 = N3.frac (2719911287971789997736615981976954447143185534327801237419465242984777931) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8a82c49bb0af2a22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P07AtanH3 = N3.frac (8995569600928216723091010346395845894583790084879) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_219d2aa6ef9a6d00
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2051273273265379522681 : Int) * (8995569600928216723091010346395845894583790084879 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-2636053071454652417509467896949526405490723730334367684978869927948657 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P07AtanDown ^ 2)) * q11EdgeS002G038082P07AtanH3) = N3.frac (-2636053071454652417509467896949526405490723730334367684978869927948657) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-2636053071454652417509467896949526405490723730334367684978869927948657 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2719911287971789997736615981976954447143185534327801237419465242984777931 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082P07AtanDown ^ 2)) * q11EdgeS002G038082P07AtanH3)) = N3.frac (2719911287971789997736615981976954447143185534327801237419465242984777931) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2719911287971789997736615981976954447143185534327801237419465242984777931 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2719911287971789997736615981976954447143185534327801237419465242984777931 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082P07AtanDown ^ 2)) * q11EdgeS002G038082P07AtanH3)) = q11EdgeS002G038082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P07AtanDown ^ 2) 2 3 q11EdgeS002G038082P07AtanH3 q11EdgeS002G038082P07AtanH2 q11EdgeS002G038082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9bd5feecdab809bc : q11EdgeS002G038082P07AtanH1 = N3.frac (1371131112915229728584003865631107646786007851214614574109592548916203313073991371292909719842829) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G038082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P07AtanH1_exact : hsum (-q11EdgeS002G038082P07AtanDown ^ 2) 1 5 = q11EdgeS002G038082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G038082P07AtanDown = N3.frac (-45290984459) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45290984459 : Int) * (-45290984459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051273273265379522681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P07AtanDown ^ 2) = (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) := pow_two q11EdgeS002G038082P07AtanDown
  have hBridge8 : (q11EdgeS002G038082P07AtanDown ^ 2) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P07AtanDown ^ 2)) = N3.frac (-2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P07AtanH1 = N3.frac (1371131112915229728584003865631107646786007851214614574109592548916203313073991371292909719842829) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9bd5feecdab809bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P07AtanH2 = N3.frac (2719911287971789997736615981976954447143185534327801237419465242984777931) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8a82c49bb0af2a22
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2051273273265379522681 : Int) * (2719911287971789997736615981976954447143185534327801237419465242984777931 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-5579281330669347959662468423486489579016547960571781520336612375461744558062108214077562753011 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P07AtanDown ^ 2)) * q11EdgeS002G038082P07AtanH2) = N3.frac (-5579281330669347959662468423486489579016547960571781520336612375461744558062108214077562753011) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-5579281330669347959662468423486489579016547960571781520336612375461744558062108214077562753011 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1371131112915229728584003865631107646786007851214614574109592548916203313073991371292909719842829 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082P07AtanDown ^ 2)) * q11EdgeS002G038082P07AtanH2)) = N3.frac (1371131112915229728584003865631107646786007851214614574109592548916203313073991371292909719842829) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1371131112915229728584003865631107646786007851214614574109592548916203313073991371292909719842829 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1371131112915229728584003865631107646786007851214614574109592548916203313073991371292909719842829 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082P07AtanDown ^ 2)) * q11EdgeS002G038082P07AtanH2)) = q11EdgeS002G038082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P07AtanDown ^ 2) 1 4 q11EdgeS002G038082P07AtanH2 q11EdgeS002G038082P07AtanH1 q11EdgeS002G038082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_df9eda304ea2e263 : q11EdgeS002G038082P07AtanH0 = N3.frac (1245442991695711475467822067127864826823815035624651251070429797196224122977074126019147863155089389585053142338559226331) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G038082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P07AtanH0_exact : hsum (-q11EdgeS002G038082P07AtanDown ^ 2) 0 6 = q11EdgeS002G038082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G038082P07AtanDown = N3.frac (-45290984459) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-45290984459 : Int) * (-45290984459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051273273265379522681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P07AtanDown ^ 2) = (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) := pow_two q11EdgeS002G038082P07AtanDown
  have hBridge8 : (q11EdgeS002G038082P07AtanDown ^ 2) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P07AtanDown ^ 2)) = N3.frac (-2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P07AtanH0 = N3.frac (1245442991695711475467822067127864826823815035624651251070429797196224122977074126019147863155089389585053142338559226331) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_df9eda304ea2e263
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P07AtanH1 = N3.frac (1371131112915229728584003865631107646786007851214614574109592548916203313073991371292909719842829) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9bd5feecdab809bc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2051273273265379522681 : Int) * (1371131112915229728584003865631107646786007851214614574109592548916203313073991371292909719842829 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-2812564606065625977177923244684858521111104463694099370172137850280342743957506150456091799664737915700832394360704549 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P07AtanDown ^ 2)) * q11EdgeS002G038082P07AtanH1) = N3.frac (-2812564606065625977177923244684858521111104463694099370172137850280342743957506150456091799664737915700832394360704549) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-2812564606065625977177923244684858521111104463694099370172137850280342743957506150456091799664737915700832394360704549 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1245442991695711475467822067127864826823815035624651251070429797196224122977074126019147863155089389585053142338559226331 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082P07AtanDown ^ 2)) * q11EdgeS002G038082P07AtanH1)) = N3.frac (1245442991695711475467822067127864826823815035624651251070429797196224122977074126019147863155089389585053142338559226331) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1245442991695711475467822067127864826823815035624651251070429797196224122977074126019147863155089389585053142338559226331 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1245442991695711475467822067127864826823815035624651251070429797196224122977074126019147863155089389585053142338559226331 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082P07AtanDown ^ 2)) * q11EdgeS002G038082P07AtanH1)) = q11EdgeS002G038082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P07AtanDown ^ 2) 0 5 q11EdgeS002G038082P07AtanH1 q11EdgeS002G038082P07AtanH0 q11EdgeS002G038082P07AtanH1_exact hBridge33
theorem q11EdgeS002G038082P07AtanP0_exact : (q11EdgeS002G038082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G038082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G038082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_504f645db55eb962 : q11EdgeS002G038082P07AtanP1 = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G038082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P07AtanP1_exact : (q11EdgeS002G038082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G038082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G038082P07AtanP1 = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_504f645db55eb962
  have hBridge2 : q11EdgeS002G038082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082P07AtanDown = N3.frac (-45290984459) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45290984459 : Int) * (-45290984459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051273273265379522681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P07AtanDown ^ 2) = (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) := pow_two q11EdgeS002G038082P07AtanDown
  have hBridge10 : (q11EdgeS002G038082P07AtanDown ^ 2) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2051273273265379522681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051273273265379522681 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P07AtanP0 * (q11EdgeS002G038082P07AtanDown ^ 2)) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2051273273265379522681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2051273273265379522681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P07AtanP0 * (q11EdgeS002G038082P07AtanDown ^ 2)) = q11EdgeS002G038082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P07AtanDown ^ 2) 0 q11EdgeS002G038082P07AtanP0 q11EdgeS002G038082P07AtanP1 q11EdgeS002G038082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_48f4b91228b0a03a : q11EdgeS002G038082P07AtanP2 = N3.frac (4207722041612864373224491500884395393427761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G038082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P07AtanP2_exact : (q11EdgeS002G038082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G038082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G038082P07AtanP2 = N3.frac (4207722041612864373224491500884395393427761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_48f4b91228b0a03a
  have hBridge2 : q11EdgeS002G038082P07AtanP1 = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_504f645db55eb962
  have hBridge3 : q11EdgeS002G038082P07AtanDown = N3.frac (-45290984459) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45290984459 : Int) * (-45290984459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051273273265379522681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P07AtanDown ^ 2) = (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) := pow_two q11EdgeS002G038082P07AtanDown
  have hBridge10 : (q11EdgeS002G038082P07AtanDown ^ 2) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2051273273265379522681 : Int) * (2051273273265379522681 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4207722041612864373224491500884395393427761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P07AtanP1 * (q11EdgeS002G038082P07AtanDown ^ 2)) = N3.frac (4207722041612864373224491500884395393427761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4207722041612864373224491500884395393427761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4207722041612864373224491500884395393427761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P07AtanP1 * (q11EdgeS002G038082P07AtanDown ^ 2)) = q11EdgeS002G038082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P07AtanDown ^ 2) 1 q11EdgeS002G038082P07AtanP1 q11EdgeS002G038082P07AtanP2 q11EdgeS002G038082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ed56746b59f90730 : q11EdgeS002G038082P07AtanP3 = N3.frac (8631187765290105768746841011535321924666328134400887418634547241) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G038082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P07AtanP3_exact : (q11EdgeS002G038082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G038082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G038082P07AtanP3 = N3.frac (8631187765290105768746841011535321924666328134400887418634547241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ed56746b59f90730
  have hBridge2 : q11EdgeS002G038082P07AtanP2 = N3.frac (4207722041612864373224491500884395393427761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_48f4b91228b0a03a
  have hBridge3 : q11EdgeS002G038082P07AtanDown = N3.frac (-45290984459) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45290984459 : Int) * (-45290984459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051273273265379522681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P07AtanDown ^ 2) = (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) := pow_two q11EdgeS002G038082P07AtanDown
  have hBridge10 : (q11EdgeS002G038082P07AtanDown ^ 2) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4207722041612864373224491500884395393427761 : Int) * (2051273273265379522681 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (8631187765290105768746841011535321924666328134400887418634547241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P07AtanP2 * (q11EdgeS002G038082P07AtanDown ^ 2)) = N3.frac (8631187765290105768746841011535321924666328134400887418634547241) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8631187765290105768746841011535321924666328134400887418634547241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (8631187765290105768746841011535321924666328134400887418634547241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P07AtanP2 * (q11EdgeS002G038082P07AtanDown ^ 2)) = q11EdgeS002G038082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P07AtanDown ^ 2) 2 q11EdgeS002G038082P07AtanP2 q11EdgeS002G038082P07AtanP3 q11EdgeS002G038082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_808edeaa3d86ef91 : q11EdgeS002G038082P07AtanP4 = N3.frac (17704924779474731544096288998544731794686797292484116629827237628979244164593125473121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G038082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P07AtanP4_exact : (q11EdgeS002G038082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G038082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G038082P07AtanP4 = N3.frac (17704924779474731544096288998544731794686797292484116629827237628979244164593125473121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_808edeaa3d86ef91
  have hBridge2 : q11EdgeS002G038082P07AtanP3 = N3.frac (8631187765290105768746841011535321924666328134400887418634547241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ed56746b59f90730
  have hBridge3 : q11EdgeS002G038082P07AtanDown = N3.frac (-45290984459) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45290984459 : Int) * (-45290984459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051273273265379522681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P07AtanDown ^ 2) = (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) := pow_two q11EdgeS002G038082P07AtanDown
  have hBridge10 : (q11EdgeS002G038082P07AtanDown ^ 2) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8631187765290105768746841011535321924666328134400887418634547241 : Int) * (2051273273265379522681 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (17704924779474731544096288998544731794686797292484116629827237628979244164593125473121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P07AtanP3 * (q11EdgeS002G038082P07AtanDown ^ 2)) = N3.frac (17704924779474731544096288998544731794686797292484116629827237628979244164593125473121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17704924779474731544096288998544731794686797292484116629827237628979244164593125473121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (17704924779474731544096288998544731794686797292484116629827237628979244164593125473121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P07AtanP3 * (q11EdgeS002G038082P07AtanDown ^ 2)) = q11EdgeS002G038082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P07AtanDown ^ 2) 3 q11EdgeS002G038082P07AtanP3 q11EdgeS002G038082P07AtanP4 q11EdgeS002G038082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8df64559b1e100be : q11EdgeS002G038082P07AtanP5 = N3.frac (36317639005310460282334752004271631503331583119342578977151485175742500516042365192204465433663793275357401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G038082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P07AtanP5_exact : (q11EdgeS002G038082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G038082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G038082P07AtanP5 = N3.frac (36317639005310460282334752004271631503331583119342578977151485175742500516042365192204465433663793275357401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8df64559b1e100be
  have hBridge2 : q11EdgeS002G038082P07AtanP4 = N3.frac (17704924779474731544096288998544731794686797292484116629827237628979244164593125473121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_808edeaa3d86ef91
  have hBridge3 : q11EdgeS002G038082P07AtanDown = N3.frac (-45290984459) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45290984459 : Int) * (-45290984459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051273273265379522681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P07AtanDown ^ 2) = (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) := pow_two q11EdgeS002G038082P07AtanDown
  have hBridge10 : (q11EdgeS002G038082P07AtanDown ^ 2) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17704924779474731544096288998544731794686797292484116629827237628979244164593125473121 : Int) * (2051273273265379522681 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (36317639005310460282334752004271631503331583119342578977151485175742500516042365192204465433663793275357401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P07AtanP4 * (q11EdgeS002G038082P07AtanDown ^ 2)) = N3.frac (36317639005310460282334752004271631503331583119342578977151485175742500516042365192204465433663793275357401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36317639005310460282334752004271631503331583119342578977151485175742500516042365192204465433663793275357401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (36317639005310460282334752004271631503331583119342578977151485175742500516042365192204465433663793275357401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P07AtanP4 * (q11EdgeS002G038082P07AtanDown ^ 2)) = q11EdgeS002G038082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P07AtanDown ^ 2) 4 q11EdgeS002G038082P07AtanP4 q11EdgeS002G038082P07AtanP5 q11EdgeS002G038082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4227fd09311f2d40 : q11EdgeS002G038082P07AtanP6 = N3.frac (74497402239693609948611468399387984518041000550908659576205729880732305579715203641187246953208403472480227322489677677060712081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G038082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P07AtanP6_exact : (q11EdgeS002G038082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G038082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G038082P07AtanP6 = N3.frac (74497402239693609948611468399387984518041000550908659576205729880732305579715203641187246953208403472480227322489677677060712081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4227fd09311f2d40
  have hBridge2 : q11EdgeS002G038082P07AtanP5 = N3.frac (36317639005310460282334752004271631503331583119342578977151485175742500516042365192204465433663793275357401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8df64559b1e100be
  have hBridge3 : q11EdgeS002G038082P07AtanDown = N3.frac (-45290984459) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-45290984459 : Int) * (-45290984459 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2051273273265379522681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P07AtanDown ^ 2) = (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanDown) := pow_two q11EdgeS002G038082P07AtanDown
  have hBridge10 : (q11EdgeS002G038082P07AtanDown ^ 2) = N3.frac (2051273273265379522681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36317639005310460282334752004271631503331583119342578977151485175742500516042365192204465433663793275357401 : Int) * (2051273273265379522681 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (74497402239693609948611468399387984518041000550908659576205729880732305579715203641187246953208403472480227322489677677060712081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P07AtanP5 * (q11EdgeS002G038082P07AtanDown ^ 2)) = N3.frac (74497402239693609948611468399387984518041000550908659576205729880732305579715203641187246953208403472480227322489677677060712081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74497402239693609948611468399387984518041000550908659576205729880732305579715203641187246953208403472480227322489677677060712081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (74497402239693609948611468399387984518041000550908659576205729880732305579715203641187246953208403472480227322489677677060712081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P07AtanP5 * (q11EdgeS002G038082P07AtanDown ^ 2)) = q11EdgeS002G038082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P07AtanDown ^ 2) 5 q11EdgeS002G038082P07AtanP5 q11EdgeS002G038082P07AtanP6 q11EdgeS002G038082P07AtanP5_exact hBridge19
def q11EdgeS002G038082P07AtanSeries : QI := ⟨((-221624938444742820232545990676859022430839408982949078828033702377718450533002798767591659335527200390851885784938132564717491875012057899353138822728873493 : Rat) / (6435 * 2 ^ 507)), ((-221624938442287276308793496319271725131136981500033435713531307270324321479935463582462898924772320334461724974607550837072667047507483494558698196502874603 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS002G038082P07AtanShifted : QI := ⟨((41856097661356247855590636561760590952561684091720558900233974702773848083381339535099629622656972943247558067613924160247308694028831925508607612066192861575047455102971 : Rat) / (613689422607421875 * 2 ^ 507)), ((41856097661590426773393919023824483848325782799099094824563541901371148828837131967243375748984495672274606620091244182827351486870643273791629993464339362267446602442757 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS002G038082P07AtanPositive : QI := ⟨((362046193396942234533333351969922001519444739207247280696638019319900774200332469954642191140313205072121961913632477469136746159957832162297651744443984858984731824805883 : Rat) / (613689422607421875 * 2 ^ 507)), ((362046193397176413452422295354948032655781034917743834232327089177573216664558097589038050363556260074139357331595466025119252076112683614153935420145889447097673518229509 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS002G038082P07AtanValue : QI := ⟨((1548129807487 : Rat) / 1099511627776), ((1548129807489 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c7745607c8347ada : q11EdgeS002G038082P07AtanSeries.lo = N3.frac (-221624938444742820232545990676859022430839408982949078828033702377718450533002798767591659335527200390851885784938132564717491875012057899353138822728873493) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G038082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d1965af69f547ae3 : q11EdgeS002G038082P07AtanSeries.hi = N3.frac (-221624938442287276308793496319271725131136981500033435713531307270324321479935463582462898924772320334461724974607550837072667047507483494558698196502874603) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G038082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P07AtanSeries_exact : atser q11EdgeS002G038082P07AtanRatio = q11EdgeS002G038082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G038082P07AtanRatio q11EdgeS002G038082P07AtanDown q11EdgeS002G038082P07AtanUp q11EdgeS002G038082P07AtanH0 q11EdgeS002G038082P07AtanP6 q11EdgeS002G038082P07AtanSeries
    q11EdgeS002G038082P07AtanDown_exact q11EdgeS002G038082P07AtanUp_exact q11EdgeS002G038082P07AtanH0_exact q11EdgeS002G038082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P07AtanDown = N3.frac (-45290984459) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G038082P07AtanUp = N3.frac (-90581968917) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G038082P07AtanH0 = N3.frac (1245442991695711475467822067127864826823815035624651251070429797196224122977074126019147863155089389585053142338559226331) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_df9eda304ea2e263
  have hBridge7 : q11EdgeS002G038082P07AtanP6 = N3.frac (74497402239693609948611468399387984518041000550908659576205729880732305579715203641187246953208403472480227322489677677060712081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4227fd09311f2d40
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-45290984459 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45290984458 rfl
  have hBridge11 : q11EdgeS002G038082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-45290984459 : Int) * (1245442991695711475467822067127864826823815035624651251070429797196224122977074126019147863155089389585053142338559226331 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (-56407339181460934492361088996865380637530133109566611169525743059264708527235569054824233406580212250452438328344800836208384589929 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanH0) = N3.frac (-56407339181460934492361088996865380637530133109566611169525743059264708527235569054824233406580212250452438328344800836208384589929) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G038082P07AtanDown) = N3.frac (45290984459) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-45290984459) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (45290984459 : Int) * (74497402239693609948611468399387984518041000550908659576205729880732305579715203641187246953208403472480227322489677677060712081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3374060687073835081104169803905850811917927561076014539194455238214998775550120273759031814066756901860303609847667172859675931660044549179 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G038082P07AtanDown) * q11EdgeS002G038082P07AtanP6) = N3.frac (3374060687073835081104169803905850811917927561076014539194455238214998775550120273759031814066756901860303609847667172859675931660044549179) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3374060687073835081104169803905850811917927561076014539194455238214998775550120273759031814066756901860303609847667172859675931660044549179 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3374060687073835081104169803905850811917927561076014539194455238214998775550120273759031814066756901860303609847667172859675931660044549179 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G038082P07AtanDown) * q11EdgeS002G038082P07AtanP6) / (13 : Rat)) = N3.frac (3374060687073835081104169803905850811917927561076014539194455238214998775550120273759031814066756901860303609847667172859675931660044549179) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-56407339181460934492361088996865380637530133109566611169525743059264708527235569054824233406580212250452438328344800836208384589929 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3374060687073835081104169803905850811917927561076014539194455238214998775550120273759031814066756901860303609847667172859675931660044549179 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-221624938444742820232545990676859022430839408982949078828033702377718450533002798767591659335527200390851885784938132564717491875012057899353138822728873493 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanH0) - (((-q11EdgeS002G038082P07AtanDown) * q11EdgeS002G038082P07AtanP6) / (13 : Rat))) = N3.frac (-221624938444742820232545990676859022430839408982949078828033702377718450533002798767591659335527200390851885784938132564717491875012057899353138822728873493) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-56407339181460934492361088996865380637530133109566611169525743059264708527235569054824233406580212250452438328344800836208384589929 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3374060687073835081104169803905850811917927561076014539194455238214998775550120273759031814066756901860303609847667172859675931660044549179 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-221624938444739479912465787580128729302733542190645280079748237123324648022316965918803864716456178949355959695605290864143742684510926820180795378625186283 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanH0) + (((-q11EdgeS002G038082P07AtanDown) * q11EdgeS002G038082P07AtanP6) / (13 : Rat))) = N3.frac (-221624938444739479912465787580128729302733542190645280079748237123324648022316965918803864716456178949355959695605290864143742684510926820180795378625186283) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-90581968917 : Int) * 549755813888 - (-45290984459 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G038082P07AtanUp - q11EdgeS002G038082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-221624938444739479912465787580128729302733542190645280079748237123324648022316965918803864716456178949355959695605290864143742684510926820180795378625186283 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-221624938442287276308793496319271725131136981500033435713531307270324321479935463582462898924772320334461724974607550837072667047507483494558698196502874603 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanH0) + (((-q11EdgeS002G038082P07AtanDown) * q11EdgeS002G038082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G038082P07AtanUp - q11EdgeS002G038082P07AtanDown)) = N3.frac (-221624938442287276308793496319271725131136981500033435713531307270324321479935463582462898924772320334461724974607550837072667047507483494558698196502874603) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G038082P07AtanSeries.lo = N3.frac (-221624938444742820232545990676859022430839408982949078828033702377718450533002798767591659335527200390851885784938132564717491875012057899353138822728873493) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c7745607c8347ada
  have hBridge53 : q11EdgeS002G038082P07AtanSeries.hi = N3.frac (-221624938442287276308793496319271725131136981500033435713531307270324321479935463582462898924772320334461724974607550837072667047507483494558698196502874603) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d1965af69f547ae3
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-221624938444742820232545990676859022430839408982949078828033702377718450533002798767591659335527200390851885784938132564717491875012057899353138822728873493 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-221624938444742820232545990676859022430839408982949078828033702377718450533002798767591659335527200390851885784938132564717491875012057899353138822728873493 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanH0) - (((-q11EdgeS002G038082P07AtanDown) * q11EdgeS002G038082P07AtanP6) / (13 : Rat))) = q11EdgeS002G038082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-221624938442287276308793496319271725131136981500033435713531307270324321479935463582462898924772320334461724974607550837072667047507483494558698196502874603 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-221624938442287276308793496319271725131136981500033435713531307270324321479935463582462898924772320334461724974607550837072667047507483494558698196502874603 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G038082P07AtanDown * q11EdgeS002G038082P07AtanH0) + (((-q11EdgeS002G038082P07AtanDown) * q11EdgeS002G038082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G038082P07AtanUp - q11EdgeS002G038082P07AtanDown)) = q11EdgeS002G038082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b362f82b66fd9bb1 : q11EdgeS002G038082P07AtanShifted.lo = N3.frac (41856097661356247855590636561760590952561684091720558900233974702773848083381339535099629622656972943247558067613924160247308694028831925508607612066192861575047455102971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G038082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a313bf8d6fe8917a : q11EdgeS002G038082P07AtanShifted.hi = N3.frac (41856097661590426773393919023824483848325782799099094824563541901371148828837131967243375748984495672274606620091244182827351486870643273791629993464339362267446602442757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G038082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P07AtanShifted_exact : atanS q11EdgeS002G038082P07AtanReduced = q11EdgeS002G038082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G038082P07AtanReduced q11EdgeS002G038082P07AtanRatio q11EdgeS002G038082P07AtanIndex q11EdgeS002G038082P07AtanSeries q11EdgeS002G038082P07AtanShifted
    q11EdgeS002G038082P07AtanIndex_exact q11EdgeS002G038082P07AtanRatio_exact q11EdgeS002G038082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G038082P07AtanSeries.lo = N3.frac (-221624938444742820232545990676859022430839408982949078828033702377718450533002798767591659335527200390851885784938132564717491875012057899353138822728873493) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c7745607c8347ada
  have hBridge9 : q11EdgeS002G038082P07AtanSeries.hi = N3.frac (-221624938442287276308793496319271725131136981500033435713531307270324321479935463582462898924772320334461724974607550837072667047507483494558698196502874603) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d1965af69f547ae3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-221624938444742820232545990676859022430839408982949078828033702377718450533002798767591659335527200390851885784938132564717491875012057899353138822728873493 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (41856097661356247855590636561760590952561684091720558900233974702773848083381339535099629622656972943247558067613924160247308694028831925508607612066192861575047455102971 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G038082P07AtanSeries.lo) = N3.frac (41856097661356247855590636561760590952561684091720558900233974702773848083381339535099629622656972943247558067613924160247308694028831925508607612066192861575047455102971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-221624938442287276308793496319271725131136981500033435713531307270324321479935463582462898924772320334461724974607550837072667047507483494558698196502874603 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (41856097661590426773393919023824483848325782799099094824563541901371148828837131967243375748984495672274606620091244182827351486870643273791629993464339362267446602442757 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G038082P07AtanSeries.hi) = N3.frac (41856097661590426773393919023824483848325782799099094824563541901371148828837131967243375748984495672274606620091244182827351486870643273791629993464339362267446602442757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G038082P07AtanShifted.lo = N3.frac (41856097661356247855590636561760590952561684091720558900233974702773848083381339535099629622656972943247558067613924160247308694028831925508607612066192861575047455102971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b362f82b66fd9bb1
  have hBridge21 : q11EdgeS002G038082P07AtanShifted.hi = N3.frac (41856097661590426773393919023824483848325782799099094824563541901371148828837131967243375748984495672274606620091244182827351486870643273791629993464339362267446602442757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a313bf8d6fe8917a
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (41856097661356247855590636561760590952561684091720558900233974702773848083381339535099629622656972943247558067613924160247308694028831925508607612066192861575047455102971 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (41856097661356247855590636561760590952561684091720558900233974702773848083381339535099629622656972943247558067613924160247308694028831925508607612066192861575047455102971 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G038082P07AtanSeries.lo) = q11EdgeS002G038082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (41856097661590426773393919023824483848325782799099094824563541901371148828837131967243375748984495672274606620091244182827351486870643273791629993464339362267446602442757 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (41856097661590426773393919023824483848325782799099094824563541901371148828837131967243375748984495672274606620091244182827351486870643273791629993464339362267446602442757 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G038082P07AtanSeries.hi) = q11EdgeS002G038082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G038082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d7d8435c967ba4fa : q11EdgeS002G038082P07AtanPositive.lo = N3.frac (362046193396942234533333351969922001519444739207247280696638019319900774200332469954642191140313205072121961913632477469136746159957832162297651744443984858984731824805883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G038082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a75f478e3060789d : q11EdgeS002G038082P07AtanPositive.hi = N3.frac (362046193397176413452422295354948032655781034917743834232327089177573216664558097589038050363556260074139357331595466025119252076112683614153935420145889447097673518229509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G038082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P07AtanPositive_exact : atanP q11EdgeS002G038082P07AtanMagnitude = q11EdgeS002G038082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G038082P07AtanMagnitude q11EdgeS002G038082P07AtanReduced q11EdgeS002G038082P07AtanShifted q11EdgeS002G038082P07AtanPositive
    q11EdgeS002G038082P07AtanReduced_exact q11EdgeS002G038082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P07AtanMagnitude = N3.frac (198563699639696647523) (32610837315625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32610837315625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32610837315624999999 rfl
  have hInt7 : (1 : Int) * 32610837315625000000 < (198563699639696647523 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165952862324071647522 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G038082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G038082P07AtanShifted.lo = N3.frac (41856097661356247855590636561760590952561684091720558900233974702773848083381339535099629622656972943247558067613924160247308694028831925508607612066192861575047455102971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b362f82b66fd9bb1
  have hBridge24 : q11EdgeS002G038082P07AtanShifted.hi = N3.frac (41856097661590426773393919023824483848325782799099094824563541901371148828837131967243375748984495672274606620091244182827351486870643273791629993464339362267446602442757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a313bf8d6fe8917a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (41856097661590426773393919023824483848325782799099094824563541901371148828837131967243375748984495672274606620091244182827351486870643273791629993464339362267446602442757 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (362046193396942234533333351969922001519444739207247280696638019319900774200332469954642191140313205072121961913632477469136746159957832162297651744443984858984731824805883 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082P07AtanShifted.hi) = N3.frac (362046193396942234533333351969922001519444739207247280696638019319900774200332469954642191140313205072121961913632477469136746159957832162297651744443984858984731824805883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (41856097661356247855590636561760590952561684091720558900233974702773848083381339535099629622656972943247558067613924160247308694028831925508607612066192861575047455102971 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (362046193397176413452422295354948032655781034917743834232327089177573216664558097589038050363556260074139357331595466025119252076112683614153935420145889447097673518229509 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082P07AtanShifted.lo) = N3.frac (362046193397176413452422295354948032655781034917743834232327089177573216664558097589038050363556260074139357331595466025119252076112683614153935420145889447097673518229509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G038082P07AtanPositive.lo = N3.frac (362046193396942234533333351969922001519444739207247280696638019319900774200332469954642191140313205072121961913632477469136746159957832162297651744443984858984731824805883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7d8435c967ba4fa
  have hBridge46 : q11EdgeS002G038082P07AtanPositive.hi = N3.frac (362046193397176413452422295354948032655781034917743834232327089177573216664558097589038050363556260074139357331595466025119252076112683614153935420145889447097673518229509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a75f478e3060789d
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (362046193396942234533333351969922001519444739207247280696638019319900774200332469954642191140313205072121961913632477469136746159957832162297651744443984858984731824805883 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (362046193396942234533333351969922001519444739207247280696638019319900774200332469954642191140313205072121961913632477469136746159957832162297651744443984858984731824805883 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082P07AtanShifted.hi) = q11EdgeS002G038082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (362046193397176413452422295354948032655781034917743834232327089177573216664558097589038050363556260074139357331595466025119252076112683614153935420145889447097673518229509 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (362046193397176413452422295354948032655781034917743834232327089177573216664558097589038050363556260074139357331595466025119252076112683614153935420145889447097673518229509 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082P07AtanShifted.lo) = q11EdgeS002G038082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G038082P07AtanValue_exact : atanI q11EdgeS002G038082P07AtanArgument = q11EdgeS002G038082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G038082P07AtanArgument q11EdgeS002G038082P07AtanMagnitude q11EdgeS002G038082P07AtanPositive q11EdgeS002G038082P07AtanValue
    q11EdgeS002G038082P07AtanMagnitude_exact q11EdgeS002G038082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P07AtanArgument = N3.frac (198563699639696647523) (32610837315625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32610837315625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32610837315624999999 rfl
  have hInt7 : (0 : Int) * 32610837315625000000 ≤ (198563699639696647523 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198563699639696647523 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G038082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082P07AtanPositive.lo = N3.frac (362046193396942234533333351969922001519444739207247280696638019319900774200332469954642191140313205072121961913632477469136746159957832162297651744443984858984731824805883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7d8435c967ba4fa
  have hBridge10 : q11EdgeS002G038082P07AtanPositive.hi = N3.frac (362046193397176413452422295354948032655781034917743834232327089177573216664558097589038050363556260074139357331595466025119252076112683614153935420145889447097673518229509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a75f478e3060789d
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1548129807487 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (362046193396942234533333351969922001519444739207247280696638019319900774200332469954642191140313205072121961913632477469136746159957832162297651744443984858984731824805883 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 189696759404865723332287399388143333027516905632598648016725198451308503279003933596715448546744984810017790793478901626261796491327230182362764012184307423147272551006208 rfl
  have hInt13 : (362046193396942234533333351969922001519444739207247280696638019319900774200332469954642191140313205072121961913632477469136746159957832162297651744443984858984731824805883 : Int) * 1099511627776 < ((1548129807487 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 67435425187561924782152001235460189244383626182429695737241841999114116104102521001353924550388721870474833869129119088390462369424387301745745204583692576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS002G038082P07AtanPositive.lo) = N3.frac (1548129807487) 1099511627776 := root129_rdn_cert (1548129807487 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1548129807489 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (362046193397176413452422295354948032655781034917743834232327089177573216664558097589038050363556260074139357331595466025119252076112683614153935420145889447097673518229509 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 190047019330746415411726997610519288353768401080987613283562014459310371525736859900760454404856678001854583440855663762580432340554973783271867814919648891136250147241983 rfl
  have hInt17 : (362046193397176413452422295354948032655781034917743834232327089177573216664558097589038050363556260074139357331595466025119252076112683614153935420145889447097673518229509 : Int) * 1099511627776 ≤ (1548129807489 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 67085165261681232702712403013084233918132130734040730470405025991112247857369594697308918692277028678638041221752356952071826520196643700836641401848351108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS002G038082P07AtanPositive.hi) = N3.frac (1548129807489) 1099511627776 := root129_rup_cert (1548129807489 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G038082P07AtanValue.lo = N3.frac (1548129807487) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G038082P07AtanValue.hi = N3.frac (1548129807489) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1548129807487 : Int) * 1099511627776 = (1548129807487 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G038082P07AtanPositive.lo) = q11EdgeS002G038082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1548129807489 : Int) * 1099511627776 = (1548129807489 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G038082P07AtanPositive.hi) = q11EdgeS002G038082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G038082P07 : EV := ⟨⟨((-363115634067 : Rat) / 549755813888), ((-726231268131 : Rat) / 1099511627776)⟩, ⟨((538075129193 : Rat) / 2199023255552), ((134518782299 : Rat) / 549755813888)⟩, ⟨((1548129807487 : Rat) / 1099511627776), ((1548129807489 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G038082P07AtU_exact : edge q11EdgeS002G038082P07U q11EdgeS002G038082Y = q11EdgeS002G038082P07 := by
  refine q11Edge082_exact q11EdgeS002G038082P07U q11EdgeS002G038082Y q11EdgeS002G038082P07LogArgument q11EdgeS002G038082P07AtanArgument q11EdgeS002G038082P07LogValue q11EdgeS002G038082P07AtanValue q11EdgeS002G038082P07
    q11EdgeS002G038082P07LogArgument_exact q11EdgeS002G038082P07AtanArgument_exact q11EdgeS002G038082P07LogValue_exact q11EdgeS002G038082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P07U = N3.frac (198563699639696647523) (157547875125708400625) := rfl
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
  have hInt17 : 0 < (157547875125708400625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157547875125708400624 rfl
  have hInt18 : (0 : Int) * 157547875125708400625 ≤ (198563699639696647523 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198563699639696647523 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G038082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252076600201133441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252076600201133440 rfl
  have hInt22 : (0 : Int) * 252076600201133441 ≤ (52177339705000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52177339705000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G038082P07LogValue.lo = N3.frac (538075129193) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G038082P07LogValue.hi = N3.frac (134518782299) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (538075129193 : Int) * (2199023255552 : Int) = (538075129193 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P07LogValue.lo) = N3.frac (538075129193) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (134518782299 : Int) * (549755813888 : Int) = (134518782299 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P07LogValue.hi) = N3.frac (134518782299) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G038082P07AtanValue.lo = N3.frac (1548129807487) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G038082P07AtanValue.hi = N3.frac (1548129807489) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((538075129193 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1660948126359 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1660948126359) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (157547875125708400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (346451441264235248392622571520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (198563699639696647523 : Int) * (-1660948126359 : Int) * (346451441264235248392622571520000 : Int) = (-329804004879465390082460488358757 : Int) * 157547875125708400625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P07LogValue.lo) - (1 : Rat))) = N3.frac (-329804004879465390082460488358757) (346451441264235248392622571520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4330643015802940604907782144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52177339705000000 : Int) * (1548129807487 : Int) * (4330643015802940604907782144 : Int) = (1262145232385710177677109375 : Int) * 252076600201133441 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G038082Y * q11EdgeS002G038082P07AtanValue.lo) = N3.frac (1262145232385710177677109375) (4330643015802940604907782144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (346451441264235248392622571520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4330643015802940604907782144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (346451441264235248392622571520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-329804004879465390082460488358757 : Int) * 4330643015802940604907782144 + (1262145232385710177677109375 : Int) * 346451441264235248392622571520000) * (346451441264235248392622571520000 : Int) = (-228832386288608575868291738358757 : Int) * 346451441264235248392622571520000 * 4330643015802940604907782144 := rfl
  have hBridge57 : ((q11EdgeS002G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P07AtanValue.lo)) = N3.frac (-228832386288608575868291738358757) (346451441264235248392622571520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((134518782299 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-415237031589 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P07LogValue.hi) - (1 : Rat)) = N3.frac (-415237031589) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (157547875125708400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86612860316058812098155642880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (198563699639696647523 : Int) * (-415237031589 : Int) * (86612860316058812098155642880000 : Int) = (-82451001219717424745885349604047 : Int) * 157547875125708400625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P07LogValue.hi) - (1 : Rat))) = N3.frac (-82451001219717424745885349604047) (86612860316058812098155642880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4330643015802940604907782144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52177339705000000 : Int) * (1548129807489 : Int) * (4330643015802940604907782144 : Int) = (1262145232387340719542890625 : Int) * 252076600201133441 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G038082Y * q11EdgeS002G038082P07AtanValue.hi) = N3.frac (1262145232387340719542890625) (4330643015802940604907782144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86612860316058812098155642880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4330643015802940604907782144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86612860316058812098155642880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-82451001219717424745885349604047 : Int) * 4330643015802940604907782144 + (1262145232387340719542890625 : Int) * 86612860316058812098155642880000) * (86612860316058812098155642880000 : Int) = (-57208096571970610355027537104047 : Int) * 86612860316058812098155642880000 * 4330643015802940604907782144 := rfl
  have hBridge77 : ((q11EdgeS002G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P07AtanValue.hi)) = N3.frac (-57208096571970610355027537104047) (86612860316058812098155642880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (346451441264235248392622571520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-726231268134 : Int) * 346451441264235248392622571520000 ≤ (-228832386288608575868291738358757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123142040818133417712104209645568 rfl
  have hInt80 : (-228832386288608575868291738358757 : Int) * 1099511627776 < ((-726231268134 : Int)+1) * 346451441264235248392622571520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223309400446101830680518361874431 rfl
  have hBridge81 : (rdn ((q11EdgeS002G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P07AtanValue.lo))) = N3.frac (-726231268134) 1099511627776 := root129_rdn_cert (-726231268134 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86612860316058812098155642880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-726231268131 : Int)-1) * 86612860316058812098155642880000 < (-57208096571970610355027537104047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57158106848507600479162652950527 rfl
  have hInt84 : (-57208096571970610355027537104047 : Int) * 1099511627776 ≤ (-726231268131 : Int) * 86612860316058812098155642880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29454753467551211618992989929472 rfl
  have hBridge85 : (rup ((q11EdgeS002G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P07AtanValue.hi))) = N3.frac (-726231268131) 1099511627776 := root129_rup_cert (-726231268131 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G038082P07.g.lo = N3.frac (-363115634067) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-726231268134 : Int) * 549755813888 = (-363115634067 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P07AtanValue.lo))) = q11EdgeS002G038082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G038082P07.g.hi = N3.frac (-726231268131) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-726231268131 : Int) * 1099511627776 = (-726231268131 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P07AtanValue.hi))) = q11EdgeS002G038082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G038082P07.l.lo = N3.frac (538075129193) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (538075129193 : Int) * 2199023255552 = (538075129193 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P07LogValue.lo) = q11EdgeS002G038082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G038082P07.l.hi = N3.frac (134518782299) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (134518782299 : Int) * 549755813888 = (134518782299 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P07LogValue.hi) = q11EdgeS002G038082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G038082P07.a.lo = N3.frac (1548129807487) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1548129807487 : Int) * 1099511627776 = (1548129807487 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G038082P07AtanValue.lo = q11EdgeS002G038082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G038082P07.a.hi = N3.frac (1548129807489) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1548129807489 : Int) * 1099511627776 = (1548129807489 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G038082P07AtanValue.hi = q11EdgeS002G038082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G038082P07_exact : edge (q11EdgeS002G038082X - pinnedEdge 7) q11EdgeS002G038082Y = q11EdgeS002G038082P07 := by
  rw [q11EdgeS002G038082P07U_exact]
  exact q11EdgeS002G038082P07AtU_exact

end Li2Lean.P0.Q11Data
end
