/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G030.Coordinates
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
def q11EdgeS004G030082P08U : Rat := ((3953375257072540097399 : Rat) / 6305973962953478005000)
def q11EdgeS004G030082P08LogArgument : Rat := ((49872466218855042531502915378816656406565201 : Rat) / 39765307621447192390648531926018780025000000)
def q11EdgeS004G030082P08AtanArgument : Rat := ((3953375257072540097399 : Rat) / 5851776678550000000000)
theorem q11EdgeS004G030082P08U_exact : q11EdgeS004G030082X - pinnedEdge 8 = q11EdgeS004G030082P08U := by
  have hBridge1 : q11EdgeS004G030082X = N3.frac (11835842710764387603649) (6305973962953478005000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11835842710764387603649 : Int) * 32 - (40 : Int) * 6305973962953478005000) * (6305973962953478005000 : Int) = (3953375257072540097399 : Int) * 6305973962953478005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G030082X - pinnedEdge 8) = N3.frac (3953375257072540097399) (6305973962953478005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G030082P08U = N3.frac (3953375257072540097399) (6305973962953478005000) := rfl
  have hInt9 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3953375257072540097399 : Int) * 6305973962953478005000 = (3953375257072540097399 : Int) * 6305973962953478005000 := rfl
  have hBridge12 : (q11EdgeS004G030082X - pinnedEdge 8) = q11EdgeS004G030082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G030082P08LogArgument_exact : q11EdgeS004G030082P08U ^ 2 + q11EdgeS004G030082Y ^ 2 = q11EdgeS004G030082P08LogArgument := by
  have hBridge1 : q11EdgeS004G030082P08U = N3.frac (3953375257072540097399) (6305973962953478005000) := rfl
  have hInt2 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3953375257072540097399 : Int) * (3953375257072540097399 : Int) * (39765307621447192390648531926018780025000000 : Int) = (15629175923233372501400415378816656406565201 : Int) * 6305973962953478005000 * 6305973962953478005000 := rfl
  have hBridge6 : (q11EdgeS004G030082P08U * q11EdgeS004G030082P08U) = N3.frac (15629175923233372501400415378816656406565201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P08U ^ 2) = (q11EdgeS004G030082P08U * q11EdgeS004G030082P08U) := pow_two q11EdgeS004G030082P08U
  have hBridge8 : (q11EdgeS004G030082P08U ^ 2) = N3.frac (15629175923233372501400415378816656406565201) (39765307621447192390648531926018780025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt10 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1590612304857887695625941277040751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1170355335710000000 : Int) * (1170355335710000000 : Int) * (1590612304857887695625941277040751201 : Int) = (1369731611824866801204100000000000000 : Int) * 1261194792590695601 * 1261194792590695601 := rfl
  have hBridge14 : (q11EdgeS004G030082Y * q11EdgeS004G030082Y) = N3.frac (1369731611824866801204100000000000000) (1590612304857887695625941277040751201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G030082Y ^ 2) = (q11EdgeS004G030082Y * q11EdgeS004G030082Y) := pow_two q11EdgeS004G030082Y
  have hBridge16 : (q11EdgeS004G030082Y ^ 2) = N3.frac (1369731611824866801204100000000000000) (1590612304857887695625941277040751201) := hBridge15.trans hBridge14
  have hInt17 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1590612304857887695625941277040751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((15629175923233372501400415378816656406565201 : Int) * 1590612304857887695625941277040751201 + (1369731611824866801204100000000000000 : Int) * 39765307621447192390648531926018780025000000) * (39765307621447192390648531926018780025000000 : Int) = (49872466218855042531502915378816656406565201 : Int) * 39765307621447192390648531926018780025000000 * 1590612304857887695625941277040751201 := rfl
  have hBridge21 : ((q11EdgeS004G030082P08U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = N3.frac (49872466218855042531502915378816656406565201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G030082P08LogArgument = N3.frac (49872466218855042531502915378816656406565201) (39765307621447192390648531926018780025000000) := rfl
  have hInt23 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49872466218855042531502915378816656406565201 : Int) * 39765307621447192390648531926018780025000000 = (49872466218855042531502915378816656406565201 : Int) * 39765307621447192390648531926018780025000000 := rfl
  have hBridge26 : ((q11EdgeS004G030082P08U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = q11EdgeS004G030082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G030082P08AtanArgument_exact : q11EdgeS004G030082P08U / q11EdgeS004G030082Y = q11EdgeS004G030082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G030082P08U = N3.frac (3953375257072540097399) (6305973962953478005000) := rfl
  have hBridge2 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1170355335710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3953375257072540097399 : Int) * 1261194792590695601 * (5851776678550000000000 : Int) = (3953375257072540097399 : Int) * 6305973962953478005000 * (1170355335710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G030082P08U / q11EdgeS004G030082Y) = N3.frac (3953375257072540097399) (5851776678550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G030082P08AtanArgument = N3.frac (3953375257072540097399) (5851776678550000000000) := rfl
  have hInt10 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3953375257072540097399 : Int) * 5851776678550000000000 = (3953375257072540097399 : Int) * 5851776678550000000000 := rfl
  have hBridge13 : (q11EdgeS004G030082P08U / q11EdgeS004G030082Y) = q11EdgeS004G030082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G030082P08LogK : Int := 0
def q11EdgeS004G030082P08LogDown : Rat := ((1378974784641 : Rat) / 1099511627776)
def q11EdgeS004G030082P08LogUp : Rat := ((689487392321 : Rat) / 549755813888)
def q11EdgeS004G030082P08LogY : Rat := ((279463156865 : Rat) / 2478486412417)
theorem q11EdgeS004G030082P08LogK_exact : logRed q11EdgeS004G030082P08LogArgument = q11EdgeS004G030082P08LogK := by
  have hBridge1 : q11EdgeS004G030082P08LogArgument = N3.frac (49872466218855042531502915378816656406565201) (39765307621447192390648531926018780025000000) := rfl
  have hInt2 : (39765307621447192390648531926018780025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-14705557304449949210285773406633181188525199 : Int) * 49872466218855042531502915378816656406565201 + (18443272635468327006741888932778730613498017 : Int) * 39765307621447192390648531926018780025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G030082P08LogArgument.num = (49872466218855042531502915378816656406565201 : Int) ∧ q11EdgeS004G030082P08LogArgument.den = (39765307621447192390648531926018780025000000 : Nat) := N3.canonical hInt2 (-14705557304449949210285773406633181188525199) (18443272635468327006741888932778730613498017) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49872466218855042531502915378816656406565201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49872466218855042531502915378816656406565201 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49872466218855042531502915378816656406565201 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 39765307621447192390648531926018780025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (39765307621447192390648531926018780025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 39765307621447192390648531926018780025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79530615242894384781297063852037560050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49872466218855042531502915378816656406565201 : Int) * 1 * (79530615242894384781297063852037560050000000 : Int) = (49872466218855042531502915378816656406565201 : Int) * 39765307621447192390648531926018780025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G030082P08LogArgument / pow2z (1 : Int)) = N3.frac (49872466218855042531502915378816656406565201) (79530615242894384781297063852037560050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (79530615242894384781297063852037560050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79530615242894384781297063852037560049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49872466218855042531502915378816656406565201 : Int) * 3 ≤ (4 : Int) * 79530615242894384781297063852037560050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168505062315012411530679509271700270980304397 rfl
  have hBridge42 : (q11EdgeS004G030082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (79530615242894384781297063852037560050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79530615242894384781297063852037560049999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (49872466218855042531502915378816656406565201 : Int) * 3 < (2 : Int) * 79530615242894384781297063852037560050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9443831829223641968085381567625150880304396 rfl
  have hBridge46 : (q11EdgeS004G030082P08LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G030082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G030082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49872466218855042531502915378816656406565201 : Int) - (Nat.log2 39765307621447192390648531926018780025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G030082P08LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS004G030082P08LogDown_exact : rdn (q11EdgeS004G030082P08LogArgument / pow2z q11EdgeS004G030082P08LogK) = q11EdgeS004G030082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G030082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G030082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P08LogArgument = N3.frac (49872466218855042531502915378816656406565201) (39765307621447192390648531926018780025000000) := rfl
  have hInt10 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49872466218855042531502915378816656406565201 : Int) * 1 * (39765307621447192390648531926018780025000000 : Int) = (49872466218855042531502915378816656406565201 : Int) * 39765307621447192390648531926018780025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P08LogArgument / pow2z q11EdgeS004G030082P08LogK) = N3.frac (49872466218855042531502915378816656406565201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (39765307621447192390648531926018780025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1378974784641 : Int) * 39765307621447192390648531926018780025000000 ≤ (49872466218855042531502915378816656406565201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28621597149828992847725424748275408561622976 rfl
  have hInt18 : (49872466218855042531502915378816656406565201 : Int) * 1099511627776 < ((1378974784641 : Int)+1) * 39765307621447192390648531926018780025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11143710471618199542923107177743371463377023 rfl
  have hBridge19 : (rdn (q11EdgeS004G030082P08LogArgument / pow2z q11EdgeS004G030082P08LogK)) = N3.frac (1378974784641) 1099511627776 := root129_rdn_cert (1378974784641 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082P08LogDown = N3.frac (1378974784641) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1378974784641 : Int) * 1099511627776 = (1378974784641 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G030082P08LogArgument / pow2z q11EdgeS004G030082P08LogK)) = q11EdgeS004G030082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082P08LogUp_exact : rup (q11EdgeS004G030082P08LogArgument / pow2z q11EdgeS004G030082P08LogK) = q11EdgeS004G030082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G030082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G030082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P08LogArgument = N3.frac (49872466218855042531502915378816656406565201) (39765307621447192390648531926018780025000000) := rfl
  have hInt10 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49872466218855042531502915378816656406565201 : Int) * 1 * (39765307621447192390648531926018780025000000 : Int) = (49872466218855042531502915378816656406565201 : Int) * 39765307621447192390648531926018780025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P08LogArgument / pow2z q11EdgeS004G030082P08LogK) = N3.frac (49872466218855042531502915378816656406565201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (39765307621447192390648531926018780025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1378974784642 : Int)-1) * 39765307621447192390648531926018780025000000 < (49872466218855042531502915378816656406565201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28621597149828992847725424748275408561622975 rfl
  have hInt18 : (49872466218855042531502915378816656406565201 : Int) * 1099511627776 ≤ (1378974784642 : Int) * 39765307621447192390648531926018780025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11143710471618199542923107177743371463377024 rfl
  have hBridge19 : (rup (q11EdgeS004G030082P08LogArgument / pow2z q11EdgeS004G030082P08LogK)) = N3.frac (1378974784642) 1099511627776 := root129_rup_cert (1378974784642 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082P08LogUp = N3.frac (689487392321) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1378974784642 : Int) * 549755813888 = (689487392321 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G030082P08LogArgument / pow2z q11EdgeS004G030082P08LogK)) = q11EdgeS004G030082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082P08LogY_exact : logCoordinate q11EdgeS004G030082P08LogDown = q11EdgeS004G030082P08LogY := by
  have hBridge1 : q11EdgeS004G030082P08LogDown = N3.frac (1378974784641) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1378974784641 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (279463156865 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G030082P08LogDown - (1 : Rat)) = N3.frac (279463156865) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1378974784641 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2478486412417 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G030082P08LogDown + (1 : Rat)) = N3.frac (2478486412417) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (279463156865 : Int) * 1099511627776 * (2478486412417 : Int) = (279463156865 : Int) * 1099511627776 * (2478486412417 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G030082P08LogDown - (1 : Rat)) / (q11EdgeS004G030082P08LogDown + (1 : Rat))) = N3.frac (279463156865) (2478486412417) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G030082P08LogDown = ((q11EdgeS004G030082P08LogDown - (1 : Rat)) / (q11EdgeS004G030082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G030082P08LogDown = N3.frac (279463156865) (2478486412417) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G030082P08LogY = N3.frac (279463156865) (2478486412417) := rfl
  have hInt23 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (279463156865 : Int) * 2478486412417 = (279463156865 : Int) * 2478486412417 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G030082P08LogDown = q11EdgeS004G030082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G030082P08LogH0 : Rat := ((6087646023905952128155843376852280484591076583839249996287475088817073244327166513677618457180113876800920598743362827970443132 : Rat) / 6061758891322503793781894523747226512390093264529660963124875672203866033332089367926284539765307810068745556193109130846815157)
def q11EdgeS004G030082P08LogH1 : Rat := ((331462824478363274618588890266588909410411190133331874541049529506286817001724317700700742795080410311 : Rat) / 986791894281156499669906974800962610585063193450893624222161204330211114744349984406514311626993055413)
def q11EdgeS004G030082P08LogH2 : Rat := ((162112945148801994610880845443906138468314974240402693189627837549841148618592 : Rat) / 803197768236000167427108370878965335820037995859397135544980309875889279848585)
def q11EdgeS004G030082P08LogH3 : Rat := ((3773106249671382354375177626485426058600274465124079 : Rat) / 26150464292949780326109543226866435225891021126966453)
def q11EdgeS004G030082P08LogH4 : Rat := ((68274740766297169899254804 : Rat) / 608146594757033449766407011)
def q11EdgeS004G030082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082P08LogP1 : Rat := ((78099656044951596628225 : Rat) / 6142894896535691411781889)
def q11EdgeS004G030082P08LogP2 : Rat := ((6099556274339744468650910820626649188866650625 : Rat) / 37735157709884242894818965695333961364922108408321)
def q11EdgeS004G030082P08LogP3 : Rat := ((476373247052760463384818019722735383142220495144523063443899088890625 : Rat) / 231803107716017364336827812663482059399722365327387340705622023052204698369)
def q11EdgeS004G030082P08LogP4 : Rat := ((37204586743837344086748345127514423068459353145166663854212727063851756165622968305812890625 : Rat) / 1423942127389836218859894624532413579487825675975315475068053685902180540756637784136384288062039041)
def q11EdgeS004G030082P08LogP5 : Rat := ((2905665427988262269157463201275868629423215878299248126867386490373412996376353657118751834930319774886490712890625 : Rat) / 8747126827305200279627553425320673178052082632798933568722764317754496440594645552563181154062493232422432260018916494728449)
def q11EdgeS004G030082P08LogP6 : Rat := ((226931470507590355514484407615439711309211489309347826668480006564455524155309895224413162653886191140106657894561195086676995293212890625 : Rat) / 53732680746803548951136229030675794819065860289581941421116754606945906820292447389270834051351431337998719377199039455344595669202491505798271260161)
theorem q11EdgeS004G030082P08LogH6_exact : hsum (q11EdgeS004G030082P08LogY ^ 2) 6 0 = q11EdgeS004G030082P08LogH6 := by
  have hBridge1 : q11EdgeS004G030082P08LogY = N3.frac (279463156865) (2478486412417) := rfl
  have hInt2 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279463156865 : Int) * (279463156865 : Int) * (6142894896535691411781889 : Int) = (78099656044951596628225 : Int) * 2478486412417 * 2478486412417 := rfl
  have hBridge6 : (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) = N3.frac (78099656044951596628225) (6142894896535691411781889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P08LogY ^ 2) = (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) := pow_two q11EdgeS004G030082P08LogY
  have hBridge8 : (q11EdgeS004G030082P08LogY ^ 2) = N3.frac (78099656044951596628225) (6142894896535691411781889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G030082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G030082P08LogH5_exact : hsum (q11EdgeS004G030082P08LogY ^ 2) 5 1 = q11EdgeS004G030082P08LogH5 := by
  have hBridge1 : q11EdgeS004G030082P08LogY = N3.frac (279463156865) (2478486412417) := rfl
  have hInt2 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279463156865 : Int) * (279463156865 : Int) * (6142894896535691411781889 : Int) = (78099656044951596628225 : Int) * 2478486412417 * 2478486412417 := rfl
  have hBridge6 : (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) = N3.frac (78099656044951596628225) (6142894896535691411781889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P08LogY ^ 2) = (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) := pow_two q11EdgeS004G030082P08LogY
  have hBridge8 : (q11EdgeS004G030082P08LogY ^ 2) = N3.frac (78099656044951596628225) (6142894896535691411781889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78099656044951596628225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6142894896535691411781889 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G030082P08LogY ^ 2) * q11EdgeS004G030082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082P08LogY ^ 2) * q11EdgeS004G030082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082P08LogY ^ 2) * q11EdgeS004G030082P08LogH6)) = q11EdgeS004G030082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P08LogY ^ 2) 5 0 q11EdgeS004G030082P08LogH6 q11EdgeS004G030082P08LogH5 q11EdgeS004G030082P08LogH6_exact hBridge32
theorem q11EdgeS004G030082P08LogH4_exact : hsum (q11EdgeS004G030082P08LogY ^ 2) 4 2 = q11EdgeS004G030082P08LogH4 := by
  have hBridge1 : q11EdgeS004G030082P08LogY = N3.frac (279463156865) (2478486412417) := rfl
  have hInt2 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279463156865 : Int) * (279463156865 : Int) * (6142894896535691411781889 : Int) = (78099656044951596628225 : Int) * 2478486412417 * 2478486412417 := rfl
  have hBridge6 : (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) = N3.frac (78099656044951596628225) (6142894896535691411781889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P08LogY ^ 2) = (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) := pow_two q11EdgeS004G030082P08LogY
  have hBridge8 : (q11EdgeS004G030082P08LogY ^ 2) = N3.frac (78099656044951596628225) (6142894896535691411781889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P08LogH4 = N3.frac (68274740766297169899254804) (608146594757033449766407011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67571843861892605529600779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78099656044951596628225 : Int) * (1 : Int) * (67571843861892605529600779 : Int) = (78099656044951596628225 : Int) * 6142894896535691411781889 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G030082P08LogY ^ 2) * q11EdgeS004G030082P08LogH5) = N3.frac (78099656044951596628225) (67571843861892605529600779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67571843861892605529600779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (608146594757033449766407011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67571843861892605529600779 + (78099656044951596628225 : Int) * 9) * (608146594757033449766407011 : Int) = (68274740766297169899254804 : Int) * 9 * 67571843861892605529600779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082P08LogY ^ 2) * q11EdgeS004G030082P08LogH5)) = N3.frac (68274740766297169899254804) (608146594757033449766407011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (608146594757033449766407011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (608146594757033449766407011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68274740766297169899254804 : Int) * 608146594757033449766407011 = (68274740766297169899254804 : Int) * 608146594757033449766407011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082P08LogY ^ 2) * q11EdgeS004G030082P08LogH5)) = q11EdgeS004G030082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P08LogY ^ 2) 4 1 q11EdgeS004G030082P08LogH5 q11EdgeS004G030082P08LogH4 q11EdgeS004G030082P08LogH5_exact hBridge32
theorem q11EdgeS004G030082P08LogH3_exact : hsum (q11EdgeS004G030082P08LogY ^ 2) 3 3 = q11EdgeS004G030082P08LogH3 := by
  have hBridge1 : q11EdgeS004G030082P08LogY = N3.frac (279463156865) (2478486412417) := rfl
  have hInt2 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279463156865 : Int) * (279463156865 : Int) * (6142894896535691411781889 : Int) = (78099656044951596628225 : Int) * 2478486412417 * 2478486412417 := rfl
  have hBridge6 : (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) = N3.frac (78099656044951596628225) (6142894896535691411781889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P08LogY ^ 2) = (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) := pow_two q11EdgeS004G030082P08LogY
  have hBridge8 : (q11EdgeS004G030082P08LogY ^ 2) = N3.frac (78099656044951596628225) (6142894896535691411781889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P08LogH3 = N3.frac (3773106249671382354375177626485426058600274465124079) (26150464292949780326109543226866435225891021126966453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P08LogH4 = N3.frac (68274740766297169899254804) (608146594757033449766407011) := rfl
  have hInt19 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (608146594757033449766407011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3735780613278540046587077603838062175127288732423779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78099656044951596628225 : Int) * (68274740766297169899254804 : Int) * (3735780613278540046587077603838062175127288732423779 : Int) = (5332233770406043969728574663909126210426533242900 : Int) * 6142894896535691411781889 * 608146594757033449766407011 := rfl
  have hBridge23 : ((q11EdgeS004G030082P08LogY ^ 2) * q11EdgeS004G030082P08LogH4) = N3.frac (5332233770406043969728574663909126210426533242900) (3735780613278540046587077603838062175127288732423779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3735780613278540046587077603838062175127288732423779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26150464292949780326109543226866435225891021126966453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3735780613278540046587077603838062175127288732423779 + (5332233770406043969728574663909126210426533242900 : Int) * 7) * (26150464292949780326109543226866435225891021126966453 : Int) = (3773106249671382354375177626485426058600274465124079 : Int) * 7 * 3735780613278540046587077603838062175127288732423779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082P08LogY ^ 2) * q11EdgeS004G030082P08LogH4)) = N3.frac (3773106249671382354375177626485426058600274465124079) (26150464292949780326109543226866435225891021126966453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26150464292949780326109543226866435225891021126966453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26150464292949780326109543226866435225891021126966453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3773106249671382354375177626485426058600274465124079 : Int) * 26150464292949780326109543226866435225891021126966453 = (3773106249671382354375177626485426058600274465124079 : Int) * 26150464292949780326109543226866435225891021126966453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082P08LogY ^ 2) * q11EdgeS004G030082P08LogH4)) = q11EdgeS004G030082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P08LogY ^ 2) 3 2 q11EdgeS004G030082P08LogH4 q11EdgeS004G030082P08LogH3 q11EdgeS004G030082P08LogH4_exact hBridge32
theorem q11EdgeS004G030082P08LogH2_exact : hsum (q11EdgeS004G030082P08LogY ^ 2) 2 4 = q11EdgeS004G030082P08LogH2 := by
  have hBridge1 : q11EdgeS004G030082P08LogY = N3.frac (279463156865) (2478486412417) := rfl
  have hInt2 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279463156865 : Int) * (279463156865 : Int) * (6142894896535691411781889 : Int) = (78099656044951596628225 : Int) * 2478486412417 * 2478486412417 := rfl
  have hBridge6 : (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) = N3.frac (78099656044951596628225) (6142894896535691411781889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P08LogY ^ 2) = (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) := pow_two q11EdgeS004G030082P08LogY
  have hBridge8 : (q11EdgeS004G030082P08LogY ^ 2) = N3.frac (78099656044951596628225) (6142894896535691411781889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P08LogH2 = N3.frac (162112945148801994610880845443906138468314974240402693189627837549841148618592) (803197768236000167427108370878965335820037995859397135544980309875889279848585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P08LogH3 = N3.frac (3773106249671382354375177626485426058600274465124079) (26150464292949780326109543226866435225891021126966453) := rfl
  have hInt19 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26150464292949780326109543226866435225891021126966453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (160639553647200033485421674175793067164007599171879427108996061975177855969717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78099656044951596628225 : Int) * (3773106249671382354375177626485426058600274465124079 : Int) * (160639553647200033485421674175793067164007599171879427108996061975177855969717 : Int) = (294678300320392225091834253622614260861475013704653216126355114932658529775 : Int) * 6142894896535691411781889 * 26150464292949780326109543226866435225891021126966453 := rfl
  have hBridge23 : ((q11EdgeS004G030082P08LogY ^ 2) * q11EdgeS004G030082P08LogH3) = N3.frac (294678300320392225091834253622614260861475013704653216126355114932658529775) (160639553647200033485421674175793067164007599171879427108996061975177855969717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (160639553647200033485421674175793067164007599171879427108996061975177855969717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (803197768236000167427108370878965335820037995859397135544980309875889279848585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 160639553647200033485421674175793067164007599171879427108996061975177855969717 + (294678300320392225091834253622614260861475013704653216126355114932658529775 : Int) * 5) * (803197768236000167427108370878965335820037995859397135544980309875889279848585 : Int) = (162112945148801994610880845443906138468314974240402693189627837549841148618592 : Int) * 5 * 160639553647200033485421674175793067164007599171879427108996061975177855969717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082P08LogY ^ 2) * q11EdgeS004G030082P08LogH3)) = N3.frac (162112945148801994610880845443906138468314974240402693189627837549841148618592) (803197768236000167427108370878965335820037995859397135544980309875889279848585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (803197768236000167427108370878965335820037995859397135544980309875889279848585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (803197768236000167427108370878965335820037995859397135544980309875889279848585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (162112945148801994610880845443906138468314974240402693189627837549841148618592 : Int) * 803197768236000167427108370878965335820037995859397135544980309875889279848585 = (162112945148801994610880845443906138468314974240402693189627837549841148618592 : Int) * 803197768236000167427108370878965335820037995859397135544980309875889279848585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082P08LogY ^ 2) * q11EdgeS004G030082P08LogH3)) = q11EdgeS004G030082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P08LogY ^ 2) 2 3 q11EdgeS004G030082P08LogH3 q11EdgeS004G030082P08LogH2 q11EdgeS004G030082P08LogH3_exact hBridge32
theorem q11EdgeS004G030082P08LogH1_exact : hsum (q11EdgeS004G030082P08LogY ^ 2) 1 5 = q11EdgeS004G030082P08LogH1 := by
  have hBridge1 : q11EdgeS004G030082P08LogY = N3.frac (279463156865) (2478486412417) := rfl
  have hInt2 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279463156865 : Int) * (279463156865 : Int) * (6142894896535691411781889 : Int) = (78099656044951596628225 : Int) * 2478486412417 * 2478486412417 := rfl
  have hBridge6 : (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) = N3.frac (78099656044951596628225) (6142894896535691411781889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P08LogY ^ 2) = (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) := pow_two q11EdgeS004G030082P08LogY
  have hBridge8 : (q11EdgeS004G030082P08LogY ^ 2) = N3.frac (78099656044951596628225) (6142894896535691411781889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P08LogH1 = N3.frac (331462824478363274618588890266588909410411190133331874541049529506286817001724317700700742795080410311) (986791894281156499669906974800962610585063193450893624222161204330211114744349984406514311626993055413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P08LogH2 = N3.frac (162112945148801994610880845443906138468314974240402693189627837549841148618592) (803197768236000167427108370878965335820037995859397135544980309875889279848585) := rfl
  have hInt19 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (803197768236000167427108370878965335820037995859397135544980309875889279848585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (986791894281156499669906974800962610585063193450893624222161204330211114744349984406514311626993055413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78099656044951596628225 : Int) * (162112945148801994610880845443906138468314974240402693189627837549841148618592 : Int) * (986791894281156499669906974800962610585063193450893624222161204330211114744349984406514311626993055413 : Int) = (2532193051311108061953231999601372548723458983033999800329128062883112086940989565195972252749391840 : Int) * 6142894896535691411781889 * 803197768236000167427108370878965335820037995859397135544980309875889279848585 := rfl
  have hBridge23 : ((q11EdgeS004G030082P08LogY ^ 2) * q11EdgeS004G030082P08LogH2) = N3.frac (2532193051311108061953231999601372548723458983033999800329128062883112086940989565195972252749391840) (986791894281156499669906974800962610585063193450893624222161204330211114744349984406514311626993055413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (986791894281156499669906974800962610585063193450893624222161204330211114744349984406514311626993055413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (986791894281156499669906974800962610585063193450893624222161204330211114744349984406514311626993055413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 986791894281156499669906974800962610585063193450893624222161204330211114744349984406514311626993055413 + (2532193051311108061953231999601372548723458983033999800329128062883112086940989565195972252749391840 : Int) * 3) * (986791894281156499669906974800962610585063193450893624222161204330211114744349984406514311626993055413 : Int) = (331462824478363274618588890266588909410411190133331874541049529506286817001724317700700742795080410311 : Int) * 3 * 986791894281156499669906974800962610585063193450893624222161204330211114744349984406514311626993055413 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082P08LogY ^ 2) * q11EdgeS004G030082P08LogH2)) = N3.frac (331462824478363274618588890266588909410411190133331874541049529506286817001724317700700742795080410311) (986791894281156499669906974800962610585063193450893624222161204330211114744349984406514311626993055413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (986791894281156499669906974800962610585063193450893624222161204330211114744349984406514311626993055413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (986791894281156499669906974800962610585063193450893624222161204330211114744349984406514311626993055413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (331462824478363274618588890266588909410411190133331874541049529506286817001724317700700742795080410311 : Int) * 986791894281156499669906974800962610585063193450893624222161204330211114744349984406514311626993055413 = (331462824478363274618588890266588909410411190133331874541049529506286817001724317700700742795080410311 : Int) * 986791894281156499669906974800962610585063193450893624222161204330211114744349984406514311626993055413 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082P08LogY ^ 2) * q11EdgeS004G030082P08LogH2)) = q11EdgeS004G030082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P08LogY ^ 2) 1 4 q11EdgeS004G030082P08LogH2 q11EdgeS004G030082P08LogH1 q11EdgeS004G030082P08LogH2_exact hBridge32
theorem q11EdgeS004G030082P08LogH0_exact : hsum (q11EdgeS004G030082P08LogY ^ 2) 0 6 = q11EdgeS004G030082P08LogH0 := by
  have hBridge1 : q11EdgeS004G030082P08LogY = N3.frac (279463156865) (2478486412417) := rfl
  have hInt2 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279463156865 : Int) * (279463156865 : Int) * (6142894896535691411781889 : Int) = (78099656044951596628225 : Int) * 2478486412417 * 2478486412417 := rfl
  have hBridge6 : (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) = N3.frac (78099656044951596628225) (6142894896535691411781889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P08LogY ^ 2) = (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) := pow_two q11EdgeS004G030082P08LogY
  have hBridge8 : (q11EdgeS004G030082P08LogY ^ 2) = N3.frac (78099656044951596628225) (6142894896535691411781889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082P08LogH0 = N3.frac (6087646023905952128155843376852280484591076583839249996287475088817073244327166513677618457180113876800920598743362827970443132) (6061758891322503793781894523747226512390093264529660963124875672203866033332089367926284539765307810068745556193109130846815157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082P08LogH1 = N3.frac (331462824478363274618588890266588909410411190133331874541049529506286817001724317700700742795080410311) (986791894281156499669906974800962610585063193450893624222161204330211114744349984406514311626993055413) := rfl
  have hInt19 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (986791894281156499669906974800962610585063193450893624222161204330211114744349984406514311626993055413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6061758891322503793781894523747226512390093264529660963124875672203866033332089367926284539765307810068745556193109130846815157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78099656044951596628225 : Int) * (331462824478363274618588890266588909410411190133331874541049529506286817001724317700700742795080410311 : Int) * (6061758891322503793781894523747226512390093264529660963124875672203866033332089367926284539765307810068745556193109130846815157 : Int) = (25887132583448334373948853105053972200983319309589033162599416613207210995077145751333917414806066732175042550253697123627975 : Int) * 6142894896535691411781889 * 986791894281156499669906974800962610585063193450893624222161204330211114744349984406514311626993055413 := rfl
  have hBridge23 : ((q11EdgeS004G030082P08LogY ^ 2) * q11EdgeS004G030082P08LogH1) = N3.frac (25887132583448334373948853105053972200983319309589033162599416613207210995077145751333917414806066732175042550253697123627975) (6061758891322503793781894523747226512390093264529660963124875672203866033332089367926284539765307810068745556193109130846815157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6061758891322503793781894523747226512390093264529660963124875672203866033332089367926284539765307810068745556193109130846815157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6061758891322503793781894523747226512390093264529660963124875672203866033332089367926284539765307810068745556193109130846815157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6061758891322503793781894523747226512390093264529660963124875672203866033332089367926284539765307810068745556193109130846815157 + (25887132583448334373948853105053972200983319309589033162599416613207210995077145751333917414806066732175042550253697123627975 : Int) * 1) * (6061758891322503793781894523747226512390093264529660963124875672203866033332089367926284539765307810068745556193109130846815157 : Int) = (6087646023905952128155843376852280484591076583839249996287475088817073244327166513677618457180113876800920598743362827970443132 : Int) * 1 * 6061758891322503793781894523747226512390093264529660963124875672203866033332089367926284539765307810068745556193109130846815157 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082P08LogY ^ 2) * q11EdgeS004G030082P08LogH1)) = N3.frac (6087646023905952128155843376852280484591076583839249996287475088817073244327166513677618457180113876800920598743362827970443132) (6061758891322503793781894523747226512390093264529660963124875672203866033332089367926284539765307810068745556193109130846815157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6061758891322503793781894523747226512390093264529660963124875672203866033332089367926284539765307810068745556193109130846815157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6061758891322503793781894523747226512390093264529660963124875672203866033332089367926284539765307810068745556193109130846815157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6087646023905952128155843376852280484591076583839249996287475088817073244327166513677618457180113876800920598743362827970443132 : Int) * 6061758891322503793781894523747226512390093264529660963124875672203866033332089367926284539765307810068745556193109130846815157 = (6087646023905952128155843376852280484591076583839249996287475088817073244327166513677618457180113876800920598743362827970443132 : Int) * 6061758891322503793781894523747226512390093264529660963124875672203866033332089367926284539765307810068745556193109130846815157 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082P08LogY ^ 2) * q11EdgeS004G030082P08LogH1)) = q11EdgeS004G030082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082P08LogY ^ 2) 0 5 q11EdgeS004G030082P08LogH1 q11EdgeS004G030082P08LogH0 q11EdgeS004G030082P08LogH1_exact hBridge32
theorem q11EdgeS004G030082P08LogP0_exact : (q11EdgeS004G030082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G030082P08LogP0 := by
  have hBridge1 : q11EdgeS004G030082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G030082P08LogP1_exact : (q11EdgeS004G030082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G030082P08LogP1 := by
  have hBridge1 : q11EdgeS004G030082P08LogP1 = N3.frac (78099656044951596628225) (6142894896535691411781889) := rfl
  have hBridge2 : q11EdgeS004G030082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082P08LogY = N3.frac (279463156865) (2478486412417) := rfl
  have hInt4 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (279463156865 : Int) * (279463156865 : Int) * (6142894896535691411781889 : Int) = (78099656044951596628225 : Int) * 2478486412417 * 2478486412417 := rfl
  have hBridge8 : (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) = N3.frac (78099656044951596628225) (6142894896535691411781889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P08LogY ^ 2) = (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) := pow_two q11EdgeS004G030082P08LogY
  have hBridge10 : (q11EdgeS004G030082P08LogY ^ 2) = N3.frac (78099656044951596628225) (6142894896535691411781889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78099656044951596628225 : Int) * (6142894896535691411781889 : Int) = (78099656044951596628225 : Int) * 1 * 6142894896535691411781889 := rfl
  have hBridge15 : (q11EdgeS004G030082P08LogP0 * (q11EdgeS004G030082P08LogY ^ 2)) = N3.frac (78099656044951596628225) (6142894896535691411781889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78099656044951596628225 : Int) * 6142894896535691411781889 = (78099656044951596628225 : Int) * 6142894896535691411781889 := rfl
  have hBridge19 : (q11EdgeS004G030082P08LogP0 * (q11EdgeS004G030082P08LogY ^ 2)) = q11EdgeS004G030082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P08LogY ^ 2) 0 q11EdgeS004G030082P08LogP0 q11EdgeS004G030082P08LogP1 q11EdgeS004G030082P08LogP0_exact hBridge19
theorem q11EdgeS004G030082P08LogP2_exact : (q11EdgeS004G030082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G030082P08LogP2 := by
  have hBridge1 : q11EdgeS004G030082P08LogP2 = N3.frac (6099556274339744468650910820626649188866650625) (37735157709884242894818965695333961364922108408321) := rfl
  have hBridge2 : q11EdgeS004G030082P08LogP1 = N3.frac (78099656044951596628225) (6142894896535691411781889) := rfl
  have hBridge3 : q11EdgeS004G030082P08LogY = N3.frac (279463156865) (2478486412417) := rfl
  have hInt4 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (279463156865 : Int) * (279463156865 : Int) * (6142894896535691411781889 : Int) = (78099656044951596628225 : Int) * 2478486412417 * 2478486412417 := rfl
  have hBridge8 : (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) = N3.frac (78099656044951596628225) (6142894896535691411781889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P08LogY ^ 2) = (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) := pow_two q11EdgeS004G030082P08LogY
  have hBridge10 : (q11EdgeS004G030082P08LogY ^ 2) = N3.frac (78099656044951596628225) (6142894896535691411781889) := hBridge9.trans hBridge8
  have hInt11 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37735157709884242894818965695333961364922108408321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78099656044951596628225 : Int) * (78099656044951596628225 : Int) * (37735157709884242894818965695333961364922108408321 : Int) = (6099556274339744468650910820626649188866650625 : Int) * 6142894896535691411781889 * 6142894896535691411781889 := rfl
  have hBridge15 : (q11EdgeS004G030082P08LogP1 * (q11EdgeS004G030082P08LogY ^ 2)) = N3.frac (6099556274339744468650910820626649188866650625) (37735157709884242894818965695333961364922108408321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37735157709884242894818965695333961364922108408321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37735157709884242894818965695333961364922108408321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6099556274339744468650910820626649188866650625 : Int) * 37735157709884242894818965695333961364922108408321 = (6099556274339744468650910820626649188866650625 : Int) * 37735157709884242894818965695333961364922108408321 := rfl
  have hBridge19 : (q11EdgeS004G030082P08LogP1 * (q11EdgeS004G030082P08LogY ^ 2)) = q11EdgeS004G030082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P08LogY ^ 2) 1 q11EdgeS004G030082P08LogP1 q11EdgeS004G030082P08LogP2 q11EdgeS004G030082P08LogP1_exact hBridge19
theorem q11EdgeS004G030082P08LogP3_exact : (q11EdgeS004G030082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G030082P08LogP3 := by
  have hBridge1 : q11EdgeS004G030082P08LogP3 = N3.frac (476373247052760463384818019722735383142220495144523063443899088890625) (231803107716017364336827812663482059399722365327387340705622023052204698369) := rfl
  have hBridge2 : q11EdgeS004G030082P08LogP2 = N3.frac (6099556274339744468650910820626649188866650625) (37735157709884242894818965695333961364922108408321) := rfl
  have hBridge3 : q11EdgeS004G030082P08LogY = N3.frac (279463156865) (2478486412417) := rfl
  have hInt4 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (279463156865 : Int) * (279463156865 : Int) * (6142894896535691411781889 : Int) = (78099656044951596628225 : Int) * 2478486412417 * 2478486412417 := rfl
  have hBridge8 : (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) = N3.frac (78099656044951596628225) (6142894896535691411781889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P08LogY ^ 2) = (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) := pow_two q11EdgeS004G030082P08LogY
  have hBridge10 : (q11EdgeS004G030082P08LogY ^ 2) = N3.frac (78099656044951596628225) (6142894896535691411781889) := hBridge9.trans hBridge8
  have hInt11 : (37735157709884242894818965695333961364922108408321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (231803107716017364336827812663482059399722365327387340705622023052204698369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6099556274339744468650910820626649188866650625 : Int) * (78099656044951596628225 : Int) * (231803107716017364336827812663482059399722365327387340705622023052204698369 : Int) = (476373247052760463384818019722735383142220495144523063443899088890625 : Int) * 37735157709884242894818965695333961364922108408321 * 6142894896535691411781889 := rfl
  have hBridge15 : (q11EdgeS004G030082P08LogP2 * (q11EdgeS004G030082P08LogY ^ 2)) = N3.frac (476373247052760463384818019722735383142220495144523063443899088890625) (231803107716017364336827812663482059399722365327387340705622023052204698369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (231803107716017364336827812663482059399722365327387340705622023052204698369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231803107716017364336827812663482059399722365327387340705622023052204698369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (476373247052760463384818019722735383142220495144523063443899088890625 : Int) * 231803107716017364336827812663482059399722365327387340705622023052204698369 = (476373247052760463384818019722735383142220495144523063443899088890625 : Int) * 231803107716017364336827812663482059399722365327387340705622023052204698369 := rfl
  have hBridge19 : (q11EdgeS004G030082P08LogP2 * (q11EdgeS004G030082P08LogY ^ 2)) = q11EdgeS004G030082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P08LogY ^ 2) 2 q11EdgeS004G030082P08LogP2 q11EdgeS004G030082P08LogP3 q11EdgeS004G030082P08LogP2_exact hBridge19
theorem q11EdgeS004G030082P08LogP4_exact : (q11EdgeS004G030082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G030082P08LogP4 := by
  have hBridge1 : q11EdgeS004G030082P08LogP4 = N3.frac (37204586743837344086748345127514423068459353145166663854212727063851756165622968305812890625) (1423942127389836218859894624532413579487825675975315475068053685902180540756637784136384288062039041) := rfl
  have hBridge2 : q11EdgeS004G030082P08LogP3 = N3.frac (476373247052760463384818019722735383142220495144523063443899088890625) (231803107716017364336827812663482059399722365327387340705622023052204698369) := rfl
  have hBridge3 : q11EdgeS004G030082P08LogY = N3.frac (279463156865) (2478486412417) := rfl
  have hInt4 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (279463156865 : Int) * (279463156865 : Int) * (6142894896535691411781889 : Int) = (78099656044951596628225 : Int) * 2478486412417 * 2478486412417 := rfl
  have hBridge8 : (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) = N3.frac (78099656044951596628225) (6142894896535691411781889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P08LogY ^ 2) = (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) := pow_two q11EdgeS004G030082P08LogY
  have hBridge10 : (q11EdgeS004G030082P08LogY ^ 2) = N3.frac (78099656044951596628225) (6142894896535691411781889) := hBridge9.trans hBridge8
  have hInt11 : (231803107716017364336827812663482059399722365327387340705622023052204698369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1423942127389836218859894624532413579487825675975315475068053685902180540756637784136384288062039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (476373247052760463384818019722735383142220495144523063443899088890625 : Int) * (78099656044951596628225 : Int) * (1423942127389836218859894624532413579487825675975315475068053685902180540756637784136384288062039041 : Int) = (37204586743837344086748345127514423068459353145166663854212727063851756165622968305812890625 : Int) * 231803107716017364336827812663482059399722365327387340705622023052204698369 * 6142894896535691411781889 := rfl
  have hBridge15 : (q11EdgeS004G030082P08LogP3 * (q11EdgeS004G030082P08LogY ^ 2)) = N3.frac (37204586743837344086748345127514423068459353145166663854212727063851756165622968305812890625) (1423942127389836218859894624532413579487825675975315475068053685902180540756637784136384288062039041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1423942127389836218859894624532413579487825675975315475068053685902180540756637784136384288062039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1423942127389836218859894624532413579487825675975315475068053685902180540756637784136384288062039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37204586743837344086748345127514423068459353145166663854212727063851756165622968305812890625 : Int) * 1423942127389836218859894624532413579487825675975315475068053685902180540756637784136384288062039041 = (37204586743837344086748345127514423068459353145166663854212727063851756165622968305812890625 : Int) * 1423942127389836218859894624532413579487825675975315475068053685902180540756637784136384288062039041 := rfl
  have hBridge19 : (q11EdgeS004G030082P08LogP3 * (q11EdgeS004G030082P08LogY ^ 2)) = q11EdgeS004G030082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P08LogY ^ 2) 3 q11EdgeS004G030082P08LogP3 q11EdgeS004G030082P08LogP4 q11EdgeS004G030082P08LogP3_exact hBridge19
theorem q11EdgeS004G030082P08LogP5_exact : (q11EdgeS004G030082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G030082P08LogP5 := by
  have hBridge1 : q11EdgeS004G030082P08LogP5 = N3.frac (2905665427988262269157463201275868629423215878299248126867386490373412996376353657118751834930319774886490712890625) (8747126827305200279627553425320673178052082632798933568722764317754496440594645552563181154062493232422432260018916494728449) := rfl
  have hBridge2 : q11EdgeS004G030082P08LogP4 = N3.frac (37204586743837344086748345127514423068459353145166663854212727063851756165622968305812890625) (1423942127389836218859894624532413579487825675975315475068053685902180540756637784136384288062039041) := rfl
  have hBridge3 : q11EdgeS004G030082P08LogY = N3.frac (279463156865) (2478486412417) := rfl
  have hInt4 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (279463156865 : Int) * (279463156865 : Int) * (6142894896535691411781889 : Int) = (78099656044951596628225 : Int) * 2478486412417 * 2478486412417 := rfl
  have hBridge8 : (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) = N3.frac (78099656044951596628225) (6142894896535691411781889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P08LogY ^ 2) = (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) := pow_two q11EdgeS004G030082P08LogY
  have hBridge10 : (q11EdgeS004G030082P08LogY ^ 2) = N3.frac (78099656044951596628225) (6142894896535691411781889) := hBridge9.trans hBridge8
  have hInt11 : (1423942127389836218859894624532413579487825675975315475068053685902180540756637784136384288062039041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8747126827305200279627553425320673178052082632798933568722764317754496440594645552563181154062493232422432260018916494728449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37204586743837344086748345127514423068459353145166663854212727063851756165622968305812890625 : Int) * (78099656044951596628225 : Int) * (8747126827305200279627553425320673178052082632798933568722764317754496440594645552563181154062493232422432260018916494728449 : Int) = (2905665427988262269157463201275868629423215878299248126867386490373412996376353657118751834930319774886490712890625 : Int) * 1423942127389836218859894624532413579487825675975315475068053685902180540756637784136384288062039041 * 6142894896535691411781889 := rfl
  have hBridge15 : (q11EdgeS004G030082P08LogP4 * (q11EdgeS004G030082P08LogY ^ 2)) = N3.frac (2905665427988262269157463201275868629423215878299248126867386490373412996376353657118751834930319774886490712890625) (8747126827305200279627553425320673178052082632798933568722764317754496440594645552563181154062493232422432260018916494728449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8747126827305200279627553425320673178052082632798933568722764317754496440594645552563181154062493232422432260018916494728449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8747126827305200279627553425320673178052082632798933568722764317754496440594645552563181154062493232422432260018916494728449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2905665427988262269157463201275868629423215878299248126867386490373412996376353657118751834930319774886490712890625 : Int) * 8747126827305200279627553425320673178052082632798933568722764317754496440594645552563181154062493232422432260018916494728449 = (2905665427988262269157463201275868629423215878299248126867386490373412996376353657118751834930319774886490712890625 : Int) * 8747126827305200279627553425320673178052082632798933568722764317754496440594645552563181154062493232422432260018916494728449 := rfl
  have hBridge19 : (q11EdgeS004G030082P08LogP4 * (q11EdgeS004G030082P08LogY ^ 2)) = q11EdgeS004G030082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P08LogY ^ 2) 4 q11EdgeS004G030082P08LogP4 q11EdgeS004G030082P08LogP5 q11EdgeS004G030082P08LogP4_exact hBridge19
theorem q11EdgeS004G030082P08LogP6_exact : (q11EdgeS004G030082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G030082P08LogP6 := by
  have hBridge1 : q11EdgeS004G030082P08LogP6 = N3.frac (226931470507590355514484407615439711309211489309347826668480006564455524155309895224413162653886191140106657894561195086676995293212890625) (53732680746803548951136229030675794819065860289581941421116754606945906820292447389270834051351431337998719377199039455344595669202491505798271260161) := rfl
  have hBridge2 : q11EdgeS004G030082P08LogP5 = N3.frac (2905665427988262269157463201275868629423215878299248126867386490373412996376353657118751834930319774886490712890625) (8747126827305200279627553425320673178052082632798933568722764317754496440594645552563181154062493232422432260018916494728449) := rfl
  have hBridge3 : q11EdgeS004G030082P08LogY = N3.frac (279463156865) (2478486412417) := rfl
  have hInt4 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (279463156865 : Int) * (279463156865 : Int) * (6142894896535691411781889 : Int) = (78099656044951596628225 : Int) * 2478486412417 * 2478486412417 := rfl
  have hBridge8 : (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) = N3.frac (78099656044951596628225) (6142894896535691411781889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P08LogY ^ 2) = (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) := pow_two q11EdgeS004G030082P08LogY
  have hBridge10 : (q11EdgeS004G030082P08LogY ^ 2) = N3.frac (78099656044951596628225) (6142894896535691411781889) := hBridge9.trans hBridge8
  have hInt11 : (8747126827305200279627553425320673178052082632798933568722764317754496440594645552563181154062493232422432260018916494728449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53732680746803548951136229030675794819065860289581941421116754606945906820292447389270834051351431337998719377199039455344595669202491505798271260161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2905665427988262269157463201275868629423215878299248126867386490373412996376353657118751834930319774886490712890625 : Int) * (78099656044951596628225 : Int) * (53732680746803548951136229030675794819065860289581941421116754606945906820292447389270834051351431337998719377199039455344595669202491505798271260161 : Int) = (226931470507590355514484407615439711309211489309347826668480006564455524155309895224413162653886191140106657894561195086676995293212890625 : Int) * 8747126827305200279627553425320673178052082632798933568722764317754496440594645552563181154062493232422432260018916494728449 * 6142894896535691411781889 := rfl
  have hBridge15 : (q11EdgeS004G030082P08LogP5 * (q11EdgeS004G030082P08LogY ^ 2)) = N3.frac (226931470507590355514484407615439711309211489309347826668480006564455524155309895224413162653886191140106657894561195086676995293212890625) (53732680746803548951136229030675794819065860289581941421116754606945906820292447389270834051351431337998719377199039455344595669202491505798271260161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53732680746803548951136229030675794819065860289581941421116754606945906820292447389270834051351431337998719377199039455344595669202491505798271260161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53732680746803548951136229030675794819065860289581941421116754606945906820292447389270834051351431337998719377199039455344595669202491505798271260161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (226931470507590355514484407615439711309211489309347826668480006564455524155309895224413162653886191140106657894561195086676995293212890625 : Int) * 53732680746803548951136229030675794819065860289581941421116754606945906820292447389270834051351431337998719377199039455344595669202491505798271260161 = (226931470507590355514484407615439711309211489309347826668480006564455524155309895224413162653886191140106657894561195086676995293212890625 : Int) * 53732680746803548951136229030675794819065860289581941421116754606945906820292447389270834051351431337998719377199039455344595669202491505798271260161 := rfl
  have hBridge19 : (q11EdgeS004G030082P08LogP5 * (q11EdgeS004G030082P08LogY ^ 2)) = q11EdgeS004G030082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P08LogY ^ 2) 5 q11EdgeS004G030082P08LogP5 q11EdgeS004G030082P08LogP6 q11EdgeS004G030082P08LogP5_exact hBridge19
def q11EdgeS004G030082P08LogPositive : QI := ⟨((7781594497 : Rat) / 34359738368), ((62252755977 : Rat) / 274877906944)⟩
theorem q11EdgeS004G030082P08LogPositive_exact : logPos q11EdgeS004G030082P08LogArgument q11EdgeS004G030082P08LogK = q11EdgeS004G030082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G030082P08LogArgument q11EdgeS004G030082P08LogK q11EdgeS004G030082P08LogDown q11EdgeS004G030082P08LogUp q11EdgeS004G030082P08LogY q11EdgeS004G030082P08LogH0 q11EdgeS004G030082P08LogP6 q11EdgeS004G030082P08LogPositive
    q11EdgeS004G030082P08LogDown_exact q11EdgeS004G030082P08LogUp_exact q11EdgeS004G030082P08LogY_exact q11EdgeS004G030082P08LogH0_exact q11EdgeS004G030082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P08LogDown = N3.frac (1378974784641) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G030082P08LogUp = N3.frac (689487392321) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G030082P08LogY = N3.frac (279463156865) (2478486412417) := rfl
  have hBridge7 : q11EdgeS004G030082P08LogH0 = N3.frac (6087646023905952128155843376852280484591076583839249996287475088817073244327166513677618457180113876800920598743362827970443132) (6061758891322503793781894523747226512390093264529660963124875672203866033332089367926284539765307810068745556193109130846815157) := rfl
  have hBridge8 : q11EdgeS004G030082P08LogP6 = N3.frac (226931470507590355514484407615439711309211489309347826668480006564455524155309895224413162653886191140106657894561195086676995293212890625) (53732680746803548951136229030675794819065860289581941421116754606945906820292447389270834051351431337998719377199039455344595669202491505798271260161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1378974784641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1378974784640 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G030082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2478486412417 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2478486412416 rfl
  have hInt15 : (0 : Int) * 2478486412417 ≤ (279463156865 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 279463156865 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G030082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6061758891322503793781894523747226512390093264529660963124875672203866033332089367926284539765307810068745556193109130846815157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15023987047490763820388359750731762250047589255216155159380706034369721212790934717874446115879249729334996003708670325769487927663268604469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (279463156865 : Int) * (6087646023905952128155843376852280484591076583839249996287475088817073244327166513677618457180113876800920598743362827970443132 : Int) * (15023987047490763820388359750731762250047589255216155159380706034369721212790934717874446115879249729334996003708670325769487927663268604469 : Int) = (1701272775717422639597997040791640170998254250728696645656437318380865547369597406792863454938545449910978957663026127870713958581677901180 : Int) * 2478486412417 * 6061758891322503793781894523747226512390093264529660963124875672203866033332089367926284539765307810068745556193109130846815157 := rfl
  have hBridge21 : (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogH0) = N3.frac (1701272775717422639597997040791640170998254250728696645656437318380865547369597406792863454938545449910978957663026127870713958581677901180) (15023987047490763820388359750731762250047589255216155159380706034369721212790934717874446115879249729334996003708670325769487927663268604469) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (15023987047490763820388359750731762250047589255216155159380706034369721212790934717874446115879249729334996003708670325769487927663268604469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15023987047490763820388359750731762250047589255216155159380706034369721212790934717874446115879249729334996003708670325769487927663268604469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1701272775717422639597997040791640170998254250728696645656437318380865547369597406792863454938545449910978957663026127870713958581677901180 : Int) * (15023987047490763820388359750731762250047589255216155159380706034369721212790934717874446115879249729334996003708670325769487927663268604469 : Int) = (3402545551434845279195994081583280341996508501457393291312874636761731094739194813585726909877090899821957915326052255741427917163355802360 : Int) * 1 * 15023987047490763820388359750731762250047589255216155159380706034369721212790934717874446115879249729334996003708670325769487927663268604469 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogH0)) = N3.frac (3402545551434845279195994081583280341996508501457393291312874636761731094739194813585726909877090899821957915326052255741427917163355802360) (15023987047490763820388359750731762250047589255216155159380706034369721212790934717874446115879249729334996003708670325769487927663268604469) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (53732680746803548951136229030675794819065860289581941421116754606945906820292447389270834051351431337998719377199039455344595669202491505798271260161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (133175719133693136380185075526073696142146539700369690713573515731459517544209399864594587345507370607394352117734387889815460596631118467723873489317034547819137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (279463156865 : Int) * (226931470507590355514484407615439711309211489309347826668480006564455524155309895224413162653886191140106657894561195086676995293212890625 : Int) * (133175719133693136380185075526073696142146539700369690713573515731459517544209399864594587345507370607394352117734387889815460596631118467723873489317034547819137 : Int) = (63418985140067844696305473785030228637556484956318542195100258425638663880331165871786890052313756336445000128018645892849880407214020722574462890625 : Int) * 2478486412417 * 53732680746803548951136229030675794819065860289581941421116754606945906820292447389270834051351431337998719377199039455344595669202491505798271260161 := rfl
  have hBridge31 : (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogP6) = N3.frac (63418985140067844696305473785030228637556484956318542195100258425638663880331165871786890052313756336445000128018645892849880407214020722574462890625) (133175719133693136380185075526073696142146539700369690713573515731459517544209399864594587345507370607394352117734387889815460596631118467723873489317034547819137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2478486412417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (279463156865 : Int) * (279463156865 : Int) * (6142894896535691411781889 : Int) = (78099656044951596628225 : Int) * 2478486412417 * 2478486412417 := rfl
  have hBridge36 : (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) = N3.frac (78099656044951596628225) (6142894896535691411781889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G030082P08LogY ^ 2) = (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogY) := pow_two q11EdgeS004G030082P08LogY
  have hBridge38 : (q11EdgeS004G030082P08LogY ^ 2) = N3.frac (78099656044951596628225) (6142894896535691411781889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6142894896535691411781889 - (78099656044951596628225 : Int) * 1) * (6142894896535691411781889 : Int) = (6064795240490739815153664 : Int) * 1 * 6142894896535691411781889 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G030082P08LogY ^ 2)) = N3.frac (6064795240490739815153664) (6142894896535691411781889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (133175719133693136380185075526073696142146539700369690713573515731459517544209399864594587345507370607394352117734387889815460596631118467723873489317034547819137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6142894896535691411781889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (131482547097859317443596246413762302791953848661556805466674781859053506597039748100645990618744662692443986423051213825036514771151014589365486778829543636467712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6064795240490739815153664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (63418985140067844696305473785030228637556484956318542195100258425638663880331165871786890052313756336445000128018645892849880407214020722574462890625 : Int) * 6142894896535691411781889 * (131482547097859317443596246413762302791953848661556805466674781859053506597039748100645990618744662692443986423051213825036514771151014589365486778829543636467712 : Int) = (63418985140067844696305473785030228637556484956318542195100258425638663880331165871786890052313756336445000128018645892849880407214020722574462890625 : Int) * 133175719133693136380185075526073696142146539700369690713573515731459517544209399864594587345507370607394352117734387889815460596631118467723873489317034547819137 * (6064795240490739815153664 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogP6) / ((1 : Rat) - (q11EdgeS004G030082P08LogY ^ 2))) = N3.frac (63418985140067844696305473785030228637556484956318542195100258425638663880331165871786890052313756336445000128018645892849880407214020722574462890625) (131482547097859317443596246413762302791953848661556805466674781859053506597039748100645990618744662692443986423051213825036514771151014589365486778829543636467712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (131482547097859317443596246413762302791953848661556805466674781859053506597039748100645990618744662692443986423051213825036514771151014589365486778829543636467712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (65741273548929658721798123206881151395976924330778402733337390929526753298519874050322995309372331346221993211525606912518257385575507294682743389414771818233856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (63418985140067844696305473785030228637556484956318542195100258425638663880331165871786890052313756336445000128018645892849880407214020722574462890625 : Int) * (65741273548929658721798123206881151395976924330778402733337390929526753298519874050322995309372331346221993211525606912518257385575507294682743389414771818233856 : Int) = (63418985140067844696305473785030228637556484956318542195100258425638663880331165871786890052313756336445000128018645892849880407214020722574462890625 : Int) * 1 * 131482547097859317443596246413762302791953848661556805466674781859053506597039748100645990618744662692443986423051213825036514771151014589365486778829543636467712 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogP6) / ((1 : Rat) - (q11EdgeS004G030082P08LogY ^ 2)))) = N3.frac (63418985140067844696305473785030228637556484956318542195100258425638663880331165871786890052313756336445000128018645892849880407214020722574462890625) (65741273548929658721798123206881151395976924330778402733337390929526753298519874050322995309372331346221993211525606912518257385575507294682743389414771818233856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G030082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G030082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G030082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G030082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((689487392321 : Int) * 1099511627776 - (1378974784641 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G030082P08LogUp - q11EdgeS004G030082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1378974784641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1378974784641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1378974784641 : Int) = (1 : Int) * 1099511627776 * (1378974784641 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G030082P08LogUp - q11EdgeS004G030082P08LogDown) / q11EdgeS004G030082P08LogDown) = N3.frac (1) (1378974784641) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (15023987047490763820388359750731762250047589255216155159380706034369721212790934717874446115879249729334996003708670325769487927663268604469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (65741273548929658721798123206881151395976924330778402733337390929526753298519874050322995309372331346221993211525606912518257385575507294682743389414771818233856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3402545551434845279195994081583280341996508501457393291312874636761731094739194813585726909877090899821957915326052255741427917163355802360 : Int) * 65741273548929658721798123206881151395976924330778402733337390929526753298519874050322995309372331346221993211525606912518257385575507294682743389414771818233856 - (63418985140067844696305473785030228637556484956318542195100258425638663880331165871786890052313756336445000128018645892849880407214020722574462890625 : Int) * 15023987047490763820388359750731762250047589255216155159380706034369721212790934717874446115879249729334996003708670325769487927663268604469) * (15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736 : Int) = (3439290344301181780160543269464553407396598682673932518489412974132656148072544707237446580345702664483910457810602742461595791561914692677623577395137443974573465 : Int) * 15023987047490763820388359750731762250047589255216155159380706034369721212790934717874446115879249729334996003708670325769487927663268604469 * 65741273548929658721798123206881151395976924330778402733337390929526753298519874050322995309372331346221993211525606912518257385575507294682743389414771818233856 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogP6) / ((1 : Rat) - (q11EdgeS004G030082P08LogY ^ 2))))) = N3.frac (3439290344301181780160543269464553407396598682673932518489412974132656148072544707237446580345702664483910457810602742461595791561914692677623577395137443974573465) (15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G030082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((3439290344301181780160543269464553407396598682673932518489412974132656148072544707237446580345702664483910457810602742461595791561914692677623577395137443974573465 : Int) * 1 + (0 : Int) * 15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736) * (15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736 : Int) = (3439290344301181780160543269464553407396598682673932518489412974132656148072544707237446580345702664483910457810602742461595791561914692677623577395137443974573465 : Int) * 15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogP6) / ((1 : Rat) - (q11EdgeS004G030082P08LogY ^ 2))))) + ((q11EdgeS004G030082P08LogK : Rat) * L2.lo)) = N3.frac (3439290344301181780160543269464553407396598682673932518489412974132656148072544707237446580345702664483910457810602742461595791561914692677623577395137443974573465) (15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (15023987047490763820388359750731762250047589255216155159380706034369721212790934717874446115879249729334996003708670325769487927663268604469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (65741273548929658721798123206881151395976924330778402733337390929526753298519874050322995309372331346221993211525606912518257385575507294682743389414771818233856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3402545551434845279195994081583280341996508501457393291312874636761731094739194813585726909877090899821957915326052255741427917163355802360 : Int) * 65741273548929658721798123206881151395976924330778402733337390929526753298519874050322995309372331346221993211525606912518257385575507294682743389414771818233856 + (63418985140067844696305473785030228637556484956318542195100258425638663880331165871786890052313756336445000128018645892849880407214020722574462890625 : Int) * 15023987047490763820388359750731762250047589255216155159380706034369721212790934717874446115879249729334996003708670325769487927663268604469) * (15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736 : Int) = (3439290344330481351295254613714246536285282648304483614539232140626792467465189769950159578978468207688079413238040332520740405964411337425756454968966845830042215 : Int) * 15023987047490763820388359750731762250047589255216155159380706034369721212790934717874446115879249729334996003708670325769487927663268604469 * 65741273548929658721798123206881151395976924330778402733337390929526753298519874050322995309372331346221993211525606912518257385575507294682743389414771818233856 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogP6) / ((1 : Rat) - (q11EdgeS004G030082P08LogY ^ 2))))) = N3.frac (3439290344330481351295254613714246536285282648304483614539232140626792467465189769950159578978468207688079413238040332520740405964411337425756454968966845830042215) (15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1378974784641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3439290344330481351295254613714246536285282648304483614539232140626792467465189769950159578978468207688079413238040332520740405964411337425756454968966845830042215 : Int) * 1378974784641 + (1 : Int) * 15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736) * (15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736 : Int) = (3439290344341494050264769353677233718902622489316946850002877048798807708003815101932081630647552663402522609632282151770100522659592242673155802571169796562129511 : Int) * 15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736 * 1378974784641 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogP6) / ((1 : Rat) - (q11EdgeS004G030082P08LogY ^ 2))))) + ((q11EdgeS004G030082P08LogUp - q11EdgeS004G030082P08LogDown) / q11EdgeS004G030082P08LogDown)) = N3.frac (3439290344341494050264769353677233718902622489316946850002877048798807708003815101932081630647552663402522609632282151770100522659592242673155802571169796562129511) (15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G030082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3439290344341494050264769353677233718902622489316946850002877048798807708003815101932081630647552663402522609632282151770100522659592242673155802571169796562129511 : Int) * 1 + (0 : Int) * 15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736) * (15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736 : Int) = (3439290344341494050264769353677233718902622489316946850002877048798807708003815101932081630647552663402522609632282151770100522659592242673155802571169796562129511 : Int) * 15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogP6) / ((1 : Rat) - (q11EdgeS004G030082P08LogY ^ 2))))) + ((q11EdgeS004G030082P08LogUp - q11EdgeS004G030082P08LogDown) / q11EdgeS004G030082P08LogDown)) + ((q11EdgeS004G030082P08LogK : Rat) * L2.hi)) = N3.frac (3439290344341494050264769353677233718902622489316946850002877048798807708003815101932081630647552663402522609632282151770100522659592242673155802571169796562129511) (15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (249011023904 : Int) * 15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736 ≤ (3439290344301181780160543269464553407396598682673932518489412974132656148072544707237446580345702664483910457810602742461595791561914692677623577395137443974573465 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8156920977910133215586602035320682106981161031171982017483560624906535642483011716156812456347029289761880668163682384643607938242189772178292311714997718006890496 rfl
  have hInt114 : (3439290344301181780160543269464553407396598682673932518489412974132656148072544707237446580345702664483910457810602742461595791561914692677623577395137443974573465 : Int) * 1099511627776 < ((249011023904 : Int)+1) * 15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7029313211892617949148764425468863865489508489237829013917376679814144369475079189467799460117979251215399763698732812148109517825752412893421411239814572005130239 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogP6) / ((1 : Rat) - (q11EdgeS004G030082P08LogY ^ 2))))) + ((q11EdgeS004G030082P08LogK : Rat) * L2.lo))) = N3.frac (249011023904) 1099511627776 := root129_rdn_cert (249011023904 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((249011023908 : Int)-1) * 15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736 < (3439290344341494050264769353677233718902622489316946850002877048798807708003815101932081630647552663402522609632282151770100522659592242673155802571169796562129511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6922028130145282750783087336847021861037722251607927319958654140297225960904917610933709162139090459098810387392640244073065818797621647725851277633074547061161983 rfl
  have hInt118 : (3439290344341494050264769353677233718902622489316946850002877048798807708003815101932081630647552663402522609632282151770100522659592242673155802571169796562129511 : Int) * 1099511627776 ≤ (249011023908 : Int) * 15186234189802751164735366460789545972470669520409811031400937304720680011958090905624611916465008540977280431862415196791717456067942185071713722954812290012020736 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8264206059657468413952279123942524111432947268801883711442283164423454051053173294690902754325918081878470044469774952718651637270320537345862445321737742950858752 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogP6) / ((1 : Rat) - (q11EdgeS004G030082P08LogY ^ 2))))) + ((q11EdgeS004G030082P08LogUp - q11EdgeS004G030082P08LogDown) / q11EdgeS004G030082P08LogDown)) + ((q11EdgeS004G030082P08LogK : Rat) * L2.hi))) = N3.frac (249011023908) 1099511627776 := root129_rup_cert (249011023908 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G030082P08LogPositive.lo = N3.frac (7781594497) (34359738368) := rfl
  have hBridge121 : q11EdgeS004G030082P08LogPositive.hi = N3.frac (62252755977) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (249011023904 : Int) * 34359738368 = (7781594497 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogP6) / ((1 : Rat) - (q11EdgeS004G030082P08LogY ^ 2))))) + ((q11EdgeS004G030082P08LogK : Rat) * L2.lo))) = q11EdgeS004G030082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (249011023908 : Int) * 274877906944 = (62252755977 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G030082P08LogY * q11EdgeS004G030082P08LogP6) / ((1 : Rat) - (q11EdgeS004G030082P08LogY ^ 2))))) + ((q11EdgeS004G030082P08LogUp - q11EdgeS004G030082P08LogDown) / q11EdgeS004G030082P08LogDown)) + ((q11EdgeS004G030082P08LogK : Rat) * L2.hi))) = q11EdgeS004G030082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G030082P08LogValue : QI := ⟨((7781594497 : Rat) / 34359738368), ((62252755977 : Rat) / 274877906944)⟩
theorem q11EdgeS004G030082P08LogValue_exact : logI q11EdgeS004G030082P08LogArgument = q11EdgeS004G030082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G030082P08LogArgument q11EdgeS004G030082P08LogK q11EdgeS004G030082P08LogPositive q11EdgeS004G030082P08LogValue q11EdgeS004G030082P08LogK_exact q11EdgeS004G030082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P08LogArgument = N3.frac (49872466218855042531502915378816656406565201) (39765307621447192390648531926018780025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (39765307621447192390648531926018780025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39765307621447192390648531926018780024999999 rfl
  have hInt7 : (0 : Int) * 39765307621447192390648531926018780025000000 < (49872466218855042531502915378816656406565201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49872466218855042531502915378816656406565200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G030082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082P08LogPositive.lo = N3.frac (7781594497) (34359738368) := rfl
  have hBridge10 : q11EdgeS004G030082P08LogPositive.hi = N3.frac (62252755977) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G030082P08LogValue.lo = N3.frac (7781594497) (34359738368) := rfl
  have hBridge12 : q11EdgeS004G030082P08LogValue.hi = N3.frac (62252755977) (274877906944) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7781594497 : Int) * 34359738368 = (7781594497 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS004G030082P08LogPositive.lo = q11EdgeS004G030082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (62252755977 : Int) * 274877906944 = (62252755977 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G030082P08LogPositive.hi = q11EdgeS004G030082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G030082P08AtanMagnitude : Rat := ((3953375257072540097399 : Rat) / 5851776678550000000000)
def q11EdgeS004G030082P08AtanReduced : Rat := ((3953375257072540097399 : Rat) / 5851776678550000000000)
def q11EdgeS004G030082P08AtanRatio : Rat := ((-1741829007359839610404 : Rat) / 35267232485417620292197)
def q11EdgeS004G030082P08AtanDown : Rat := ((-54304268077 : Rat) / 1099511627776)
def q11EdgeS004G030082P08AtanUp : Rat := ((-13576067019 : Rat) / 274877906944)
def q11EdgeS004G030082P08AtanIndex : Nat := 3
theorem q11EdgeS004G030082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G030082P08AtanArgument = q11EdgeS004G030082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G030082P08AtanArgument = N3.frac (3953375257072540097399) (5851776678550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt5 : (0 : Int) * 5851776678550000000000 ≤ (3953375257072540097399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3953375257072540097399 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G030082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G030082P08AtanMagnitude = N3.frac (3953375257072540097399) (5851776678550000000000) := rfl
  have hInt8 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3953375257072540097399 : Int) * 5851776678550000000000 = (3953375257072540097399 : Int) * 5851776678550000000000 := rfl
  have hBridge11 : q11EdgeS004G030082P08AtanArgument = q11EdgeS004G030082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G030082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G030082P08AtanMagnitude = q11EdgeS004G030082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G030082P08AtanMagnitude = N3.frac (3953375257072540097399) (5851776678550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (3953375257072540097399 : Int) * 1 ≤ (1 : Int) * 5851776678550000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1898401421477459902601 rfl
  have hBridge6 : q11EdgeS004G030082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G030082P08AtanReduced = N3.frac (3953375257072540097399) (5851776678550000000000) := rfl
  have hInt8 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3953375257072540097399 : Int) * 5851776678550000000000 = (3953375257072540097399 : Int) * 5851776678550000000000 := rfl
  have hBridge11 : q11EdgeS004G030082P08AtanMagnitude = q11EdgeS004G030082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G030082P08AtanIndex_exact : atIdx q11EdgeS004G030082P08AtanReduced = q11EdgeS004G030082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G030082P08AtanReduced = N3.frac (3953375257072540097399) (5851776678550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt12 : (1 : Int) * 5851776678550000000000 ≤ (3953375257072540097399 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25775225378030320779192 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt24 : (3 : Int) * 5851776678550000000000 ≤ (3953375257072540097399 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14071672020930320779192 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt36 : (5 : Int) * 5851776678550000000000 ≤ (3953375257072540097399 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2368118663830320779192 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G030082P08AtanIndex]
theorem q11EdgeS004G030082P08AtanRatio_exact : (q11EdgeS004G030082P08AtanReduced - (q11EdgeS004G030082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G030082P08AtanReduced * ((q11EdgeS004G030082P08AtanIndex : Rat) / 4)) = q11EdgeS004G030082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G030082P08AtanReduced = N3.frac (3953375257072540097399) (5851776678550000000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G030082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G030082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G030082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G030082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3953375257072540097399 : Int) * 4 - (3 : Int) * 5851776678550000000000) * (5851776678550000000000 : Int) = (-435457251839959902601 : Int) * 5851776678550000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G030082P08AtanReduced - ((q11EdgeS004G030082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-435457251839959902601) (5851776678550000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23407106714200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3953375257072540097399 : Int) * (3 : Int) * (23407106714200000000000 : Int) = (11860125771217620292197 : Int) * 5851776678550000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G030082P08AtanReduced * ((q11EdgeS004G030082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (11860125771217620292197) (23407106714200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23407106714200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23407106714200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 23407106714200000000000 + (11860125771217620292197 : Int) * 1) * (23407106714200000000000 : Int) = (35267232485417620292197 : Int) * 1 * 23407106714200000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G030082P08AtanReduced * ((q11EdgeS004G030082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (35267232485417620292197) (23407106714200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (23407106714200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35267232485417620292197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35267232485417620292197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-435457251839959902601 : Int) * 23407106714200000000000 * (35267232485417620292197 : Int) = (-1741829007359839610404 : Int) * 5851776678550000000000 * (35267232485417620292197 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G030082P08AtanReduced - ((q11EdgeS004G030082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082P08AtanReduced * ((q11EdgeS004G030082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1741829007359839610404) (35267232485417620292197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G030082P08AtanRatio = N3.frac (-1741829007359839610404) (35267232485417620292197) := rfl
  have hInt35 : (35267232485417620292197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (35267232485417620292197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1741829007359839610404 : Int) * 35267232485417620292197 = (-1741829007359839610404 : Int) * 35267232485417620292197 := rfl
  have hBridge38 : ((q11EdgeS004G030082P08AtanReduced - ((q11EdgeS004G030082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082P08AtanReduced * ((q11EdgeS004G030082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G030082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G030082P08AtanDown_exact : rdn q11EdgeS004G030082P08AtanRatio = q11EdgeS004G030082P08AtanDown := by
  have hBridge1 : q11EdgeS004G030082P08AtanRatio = N3.frac (-1741829007359839610404) (35267232485417620292197) := rfl
  have hInt2 : 0 < (35267232485417620292197 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-54304268077 : Int) * 35267232485417620292197 ≤ (-1741829007359839610404 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32329911441277254313665 rfl
  have hInt4 : (-1741829007359839610404 : Int) * 1099511627776 < ((-54304268077 : Int)+1) * 35267232485417620292197 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2937321044140365978531 rfl
  have hBridge5 : (rdn q11EdgeS004G030082P08AtanRatio) = N3.frac (-54304268077) 1099511627776 := root129_rdn_cert (-54304268077 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082P08AtanDown = N3.frac (-54304268077) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-54304268077 : Int) * 1099511627776 = (-54304268077 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G030082P08AtanRatio) = q11EdgeS004G030082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G030082P08AtanUp_exact : rup q11EdgeS004G030082P08AtanRatio = q11EdgeS004G030082P08AtanUp := by
  have hBridge1 : q11EdgeS004G030082P08AtanRatio = N3.frac (-1741829007359839610404) (35267232485417620292197) := rfl
  have hInt2 : 0 < (35267232485417620292197 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-54304268076 : Int)-1) * 35267232485417620292197 < (-1741829007359839610404 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32329911441277254313664 rfl
  have hInt4 : (-1741829007359839610404 : Int) * 1099511627776 ≤ (-54304268076 : Int) * 35267232485417620292197 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2937321044140365978532 rfl
  have hBridge5 : (rup q11EdgeS004G030082P08AtanRatio) = N3.frac (-54304268076) 1099511627776 := root129_rup_cert (-54304268076 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082P08AtanUp = N3.frac (-13576067019) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-54304268076 : Int) * 274877906944 = (-13576067019 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G030082P08AtanRatio) = q11EdgeS004G030082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G030082P08AtanH0 : Rat := ((8940231196931752347954035651968439597737151132183117275659377977952848975580001562615484565509124668257716935893773646652653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G030082P08AtanH1 : Rat := ((2463460533401348066480672037124179654861614666919421830367009645531723787851357060784686616914376603 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G030082P08AtanH2 : Rat := ((1222295654695488724895367678806075074462219284236680598558824021218779696413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G030082P08AtanH3 : Rat := ((144414699877356581537197322451320319543722304292399 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G030082P08AtanH4 : Rat := ((13271643433978512790266575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G030082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082P08AtanP1 : Rat := ((2948953531378681277929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G030082P08AtanP2 : Rat := ((8696326930230794944488033344851940542529041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G030082P08AtanP3 : Rat := ((25645064010927629591713109972035151816769568324934193819474836089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G030082P08AtanP4 : Rat := ((75626102077457361482171545185549049198736868268044272392382454880690884716840328379681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G030082P08AtanP5 : Rat := ((223017860785722510624273727111728141089172089793019582304192391805957930344378428989454504461472606997360649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G030082P08AtanP6 : Rat := ((657669308124575520614966238237443387727149246693053457295513462450188474869866031427505813246422909678717872311989337093416815921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G030082P08AtanH6_exact : hsum (-q11EdgeS004G030082P08AtanDown ^ 2) 6 0 = q11EdgeS004G030082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G030082P08AtanDown = N3.frac (-54304268077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54304268077 : Int) * (-54304268077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2948953531378681277929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P08AtanDown ^ 2) = (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) := pow_two q11EdgeS004G030082P08AtanDown
  have hBridge8 : (q11EdgeS004G030082P08AtanDown ^ 2) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P08AtanDown ^ 2)) = N3.frac (-2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G030082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G030082P08AtanH5_exact : hsum (-q11EdgeS004G030082P08AtanDown ^ 2) 5 1 = q11EdgeS004G030082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G030082P08AtanDown = N3.frac (-54304268077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54304268077 : Int) * (-54304268077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2948953531378681277929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P08AtanDown ^ 2) = (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) := pow_two q11EdgeS004G030082P08AtanDown
  have hBridge8 : (q11EdgeS004G030082P08AtanDown ^ 2) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P08AtanDown ^ 2)) = N3.frac (-2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2948953531378681277929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P08AtanDown ^ 2)) * q11EdgeS004G030082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082P08AtanDown ^ 2)) * q11EdgeS004G030082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082P08AtanDown ^ 2)) * q11EdgeS004G030082P08AtanH6)) = q11EdgeS004G030082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P08AtanDown ^ 2) 5 0 q11EdgeS004G030082P08AtanH6 q11EdgeS004G030082P08AtanH5 q11EdgeS004G030082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8702558a80554c89 : q11EdgeS004G030082P08AtanH4 = N3.frac (13271643433978512790266575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G030082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P08AtanH4_exact : hsum (-q11EdgeS004G030082P08AtanDown ^ 2) 4 2 = q11EdgeS004G030082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G030082P08AtanDown = N3.frac (-54304268077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54304268077 : Int) * (-54304268077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2948953531378681277929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P08AtanDown ^ 2) = (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) := pow_two q11EdgeS004G030082P08AtanDown
  have hBridge8 : (q11EdgeS004G030082P08AtanDown ^ 2) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P08AtanDown ^ 2)) = N3.frac (-2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P08AtanH4 = N3.frac (13271643433978512790266575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8702558a80554c89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2948953531378681277929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2948953531378681277929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P08AtanDown ^ 2)) * q11EdgeS004G030082P08AtanH5) = N3.frac (-2948953531378681277929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2948953531378681277929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13271643433978512790266575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082P08AtanDown ^ 2)) * q11EdgeS004G030082P08AtanH5)) = N3.frac (13271643433978512790266575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13271643433978512790266575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13271643433978512790266575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082P08AtanDown ^ 2)) * q11EdgeS004G030082P08AtanH5)) = q11EdgeS004G030082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P08AtanDown ^ 2) 4 1 q11EdgeS004G030082P08AtanH5 q11EdgeS004G030082P08AtanH4 q11EdgeS004G030082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8cf075a31578c7c8 : q11EdgeS004G030082P08AtanH3 = N3.frac (144414699877356581537197322451320319543722304292399) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G030082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P08AtanH3_exact : hsum (-q11EdgeS004G030082P08AtanDown ^ 2) 3 3 = q11EdgeS004G030082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G030082P08AtanDown = N3.frac (-54304268077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54304268077 : Int) * (-54304268077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2948953531378681277929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P08AtanDown ^ 2) = (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) := pow_two q11EdgeS004G030082P08AtanDown
  have hBridge8 : (q11EdgeS004G030082P08AtanDown ^ 2) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P08AtanDown ^ 2)) = N3.frac (-2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P08AtanH3 = N3.frac (144414699877356581537197322451320319543722304292399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8cf075a31578c7c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P08AtanH4 = N3.frac (13271643433978512790266575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8702558a80554c89
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2948953531378681277929 : Int) * (13271643433978512790266575 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-39137459771829623566782283941671343173573923175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P08AtanDown ^ 2)) * q11EdgeS004G030082P08AtanH4) = N3.frac (-39137459771829623566782283941671343173573923175) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-39137459771829623566782283941671343173573923175 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144414699877356581537197322451320319543722304292399 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082P08AtanDown ^ 2)) * q11EdgeS004G030082P08AtanH4)) = N3.frac (144414699877356581537197322451320319543722304292399) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144414699877356581537197322451320319543722304292399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144414699877356581537197322451320319543722304292399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082P08AtanDown ^ 2)) * q11EdgeS004G030082P08AtanH4)) = q11EdgeS004G030082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P08AtanDown ^ 2) 3 2 q11EdgeS004G030082P08AtanH4 q11EdgeS004G030082P08AtanH3 q11EdgeS004G030082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1c27e5174e71a5b6 : q11EdgeS004G030082P08AtanH2 = N3.frac (1222295654695488724895367678806075074462219284236680598558824021218779696413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G030082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P08AtanH2_exact : hsum (-q11EdgeS004G030082P08AtanDown ^ 2) 2 4 = q11EdgeS004G030082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G030082P08AtanDown = N3.frac (-54304268077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54304268077 : Int) * (-54304268077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2948953531378681277929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P08AtanDown ^ 2) = (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) := pow_two q11EdgeS004G030082P08AtanDown
  have hBridge8 : (q11EdgeS004G030082P08AtanDown ^ 2) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P08AtanDown ^ 2)) = N3.frac (-2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P08AtanH2 = N3.frac (1222295654695488724895367678806075074462219284236680598558824021218779696413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1c27e5174e71a5b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P08AtanH3 = N3.frac (144414699877356581537197322451320319543722304292399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8cf075a31578c7c8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2948953531378681277929 : Int) * (144414699877356581537197322451320319543722304292399 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-425872239186323101171497841753491401245411259624667883889815255401161671 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P08AtanDown ^ 2)) * q11EdgeS004G030082P08AtanH3) = N3.frac (-425872239186323101171497841753491401245411259624667883889815255401161671) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-425872239186323101171497841753491401245411259624667883889815255401161671 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222295654695488724895367678806075074462219284236680598558824021218779696413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082P08AtanDown ^ 2)) * q11EdgeS004G030082P08AtanH3)) = N3.frac (1222295654695488724895367678806075074462219284236680598558824021218779696413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222295654695488724895367678806075074462219284236680598558824021218779696413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222295654695488724895367678806075074462219284236680598558824021218779696413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082P08AtanDown ^ 2)) * q11EdgeS004G030082P08AtanH3)) = q11EdgeS004G030082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P08AtanDown ^ 2) 2 3 q11EdgeS004G030082P08AtanH3 q11EdgeS004G030082P08AtanH2 q11EdgeS004G030082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6e0b7b0287ccff03 : q11EdgeS004G030082P08AtanH1 = N3.frac (2463460533401348066480672037124179654861614666919421830367009645531723787851357060784686616914376603) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G030082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P08AtanH1_exact : hsum (-q11EdgeS004G030082P08AtanDown ^ 2) 1 5 = q11EdgeS004G030082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G030082P08AtanDown = N3.frac (-54304268077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54304268077 : Int) * (-54304268077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2948953531378681277929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P08AtanDown ^ 2) = (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) := pow_two q11EdgeS004G030082P08AtanDown
  have hBridge8 : (q11EdgeS004G030082P08AtanDown ^ 2) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P08AtanDown ^ 2)) = N3.frac (-2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P08AtanH1 = N3.frac (2463460533401348066480672037124179654861614666919421830367009645531723787851357060784686616914376603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6e0b7b0287ccff03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P08AtanH2 = N3.frac (1222295654695488724895367678806075074462219284236680598558824021218779696413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1c27e5174e71a5b6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2948953531378681277929 : Int) * (1222295654695488724895367678806075074462219284236680598558824021218779696413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3604493087303078685578033501653037504509056402512118921823411502939995425282774491834593497368677 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P08AtanDown ^ 2)) * q11EdgeS004G030082P08AtanH2) = N3.frac (-3604493087303078685578033501653037504509056402512118921823411502939995425282774491834593497368677) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3604493087303078685578033501653037504509056402512118921823411502939995425282774491834593497368677 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463460533401348066480672037124179654861614666919421830367009645531723787851357060784686616914376603 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082P08AtanDown ^ 2)) * q11EdgeS004G030082P08AtanH2)) = N3.frac (2463460533401348066480672037124179654861614666919421830367009645531723787851357060784686616914376603) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463460533401348066480672037124179654861614666919421830367009645531723787851357060784686616914376603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463460533401348066480672037124179654861614666919421830367009645531723787851357060784686616914376603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082P08AtanDown ^ 2)) * q11EdgeS004G030082P08AtanH2)) = q11EdgeS004G030082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P08AtanDown ^ 2) 1 4 q11EdgeS004G030082P08AtanH2 q11EdgeS004G030082P08AtanH1 q11EdgeS004G030082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9c5f0dbc4a17ca93 : q11EdgeS004G030082P08AtanH0 = N3.frac (8940231196931752347954035651968439597737151132183117275659377977952848975580001562615484565509124668257716935893773646652653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G030082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P08AtanH0_exact : hsum (-q11EdgeS004G030082P08AtanDown ^ 2) 0 6 = q11EdgeS004G030082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G030082P08AtanDown = N3.frac (-54304268077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54304268077 : Int) * (-54304268077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2948953531378681277929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082P08AtanDown ^ 2) = (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) := pow_two q11EdgeS004G030082P08AtanDown
  have hBridge8 : (q11EdgeS004G030082P08AtanDown ^ 2) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082P08AtanDown ^ 2)) = N3.frac (-2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082P08AtanH0 = N3.frac (8940231196931752347954035651968439597737151132183117275659377977952848975580001562615484565509124668257716935893773646652653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9c5f0dbc4a17ca93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082P08AtanH1 = N3.frac (2463460533401348066480672037124179654861614666919421830367009645531723787851357060784686616914376603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6e0b7b0287ccff03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2948953531378681277929 : Int) * (2463460533401348066480672037124179654861614666919421830367009645531723787851357060784686616914376603 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-7264630639385915203724279021996546815279439970142196298856692460495034708353176776236583606552917667687554991796417895187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082P08AtanDown ^ 2)) * q11EdgeS004G030082P08AtanH1) = N3.frac (-7264630639385915203724279021996546815279439970142196298856692460495034708353176776236583606552917667687554991796417895187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-7264630639385915203724279021996546815279439970142196298856692460495034708353176776236583606552917667687554991796417895187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8940231196931752347954035651968439597737151132183117275659377977952848975580001562615484565509124668257716935893773646652653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082P08AtanDown ^ 2)) * q11EdgeS004G030082P08AtanH1)) = N3.frac (8940231196931752347954035651968439597737151132183117275659377977952848975580001562615484565509124668257716935893773646652653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8940231196931752347954035651968439597737151132183117275659377977952848975580001562615484565509124668257716935893773646652653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8940231196931752347954035651968439597737151132183117275659377977952848975580001562615484565509124668257716935893773646652653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082P08AtanDown ^ 2)) * q11EdgeS004G030082P08AtanH1)) = q11EdgeS004G030082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082P08AtanDown ^ 2) 0 5 q11EdgeS004G030082P08AtanH1 q11EdgeS004G030082P08AtanH0 q11EdgeS004G030082P08AtanH1_exact hBridge33
theorem q11EdgeS004G030082P08AtanP0_exact : (q11EdgeS004G030082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G030082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G030082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b0c2357e7b1d8fc8 : q11EdgeS004G030082P08AtanP1 = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G030082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P08AtanP1_exact : (q11EdgeS004G030082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G030082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G030082P08AtanP1 = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b0c2357e7b1d8fc8
  have hBridge2 : q11EdgeS004G030082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082P08AtanDown = N3.frac (-54304268077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54304268077 : Int) * (-54304268077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2948953531378681277929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P08AtanDown ^ 2) = (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) := pow_two q11EdgeS004G030082P08AtanDown
  have hBridge10 : (q11EdgeS004G030082P08AtanDown ^ 2) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2948953531378681277929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2948953531378681277929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P08AtanP0 * (q11EdgeS004G030082P08AtanDown ^ 2)) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2948953531378681277929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2948953531378681277929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P08AtanP0 * (q11EdgeS004G030082P08AtanDown ^ 2)) = q11EdgeS004G030082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P08AtanDown ^ 2) 0 q11EdgeS004G030082P08AtanP0 q11EdgeS004G030082P08AtanP1 q11EdgeS004G030082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cf705b5aa4c98578 : q11EdgeS004G030082P08AtanP2 = N3.frac (8696326930230794944488033344851940542529041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G030082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P08AtanP2_exact : (q11EdgeS004G030082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G030082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G030082P08AtanP2 = N3.frac (8696326930230794944488033344851940542529041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cf705b5aa4c98578
  have hBridge2 : q11EdgeS004G030082P08AtanP1 = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b0c2357e7b1d8fc8
  have hBridge3 : q11EdgeS004G030082P08AtanDown = N3.frac (-54304268077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54304268077 : Int) * (-54304268077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2948953531378681277929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P08AtanDown ^ 2) = (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) := pow_two q11EdgeS004G030082P08AtanDown
  have hBridge10 : (q11EdgeS004G030082P08AtanDown ^ 2) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2948953531378681277929 : Int) * (2948953531378681277929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (8696326930230794944488033344851940542529041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P08AtanP1 * (q11EdgeS004G030082P08AtanDown ^ 2)) = N3.frac (8696326930230794944488033344851940542529041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8696326930230794944488033344851940542529041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (8696326930230794944488033344851940542529041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P08AtanP1 * (q11EdgeS004G030082P08AtanDown ^ 2)) = q11EdgeS004G030082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P08AtanDown ^ 2) 1 q11EdgeS004G030082P08AtanP1 q11EdgeS004G030082P08AtanP2 q11EdgeS004G030082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_97b9b247f596bf01 : q11EdgeS004G030082P08AtanP3 = N3.frac (25645064010927629591713109972035151816769568324934193819474836089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G030082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P08AtanP3_exact : (q11EdgeS004G030082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G030082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G030082P08AtanP3 = N3.frac (25645064010927629591713109972035151816769568324934193819474836089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97b9b247f596bf01
  have hBridge2 : q11EdgeS004G030082P08AtanP2 = N3.frac (8696326930230794944488033344851940542529041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cf705b5aa4c98578
  have hBridge3 : q11EdgeS004G030082P08AtanDown = N3.frac (-54304268077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54304268077 : Int) * (-54304268077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2948953531378681277929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P08AtanDown ^ 2) = (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) := pow_two q11EdgeS004G030082P08AtanDown
  have hBridge10 : (q11EdgeS004G030082P08AtanDown ^ 2) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8696326930230794944488033344851940542529041 : Int) * (2948953531378681277929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (25645064010927629591713109972035151816769568324934193819474836089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P08AtanP2 * (q11EdgeS004G030082P08AtanDown ^ 2)) = N3.frac (25645064010927629591713109972035151816769568324934193819474836089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25645064010927629591713109972035151816769568324934193819474836089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (25645064010927629591713109972035151816769568324934193819474836089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P08AtanP2 * (q11EdgeS004G030082P08AtanDown ^ 2)) = q11EdgeS004G030082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P08AtanDown ^ 2) 2 q11EdgeS004G030082P08AtanP2 q11EdgeS004G030082P08AtanP3 q11EdgeS004G030082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_42e32e866455a876 : q11EdgeS004G030082P08AtanP4 = N3.frac (75626102077457361482171545185549049198736868268044272392382454880690884716840328379681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G030082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P08AtanP4_exact : (q11EdgeS004G030082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G030082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G030082P08AtanP4 = N3.frac (75626102077457361482171545185549049198736868268044272392382454880690884716840328379681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_42e32e866455a876
  have hBridge2 : q11EdgeS004G030082P08AtanP3 = N3.frac (25645064010927629591713109972035151816769568324934193819474836089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97b9b247f596bf01
  have hBridge3 : q11EdgeS004G030082P08AtanDown = N3.frac (-54304268077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54304268077 : Int) * (-54304268077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2948953531378681277929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P08AtanDown ^ 2) = (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) := pow_two q11EdgeS004G030082P08AtanDown
  have hBridge10 : (q11EdgeS004G030082P08AtanDown ^ 2) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25645064010927629591713109972035151816769568324934193819474836089 : Int) * (2948953531378681277929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (75626102077457361482171545185549049198736868268044272392382454880690884716840328379681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P08AtanP3 * (q11EdgeS004G030082P08AtanDown ^ 2)) = N3.frac (75626102077457361482171545185549049198736868268044272392382454880690884716840328379681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75626102077457361482171545185549049198736868268044272392382454880690884716840328379681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (75626102077457361482171545185549049198736868268044272392382454880690884716840328379681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P08AtanP3 * (q11EdgeS004G030082P08AtanDown ^ 2)) = q11EdgeS004G030082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P08AtanDown ^ 2) 3 q11EdgeS004G030082P08AtanP3 q11EdgeS004G030082P08AtanP4 q11EdgeS004G030082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_947f13020d3de88a : q11EdgeS004G030082P08AtanP5 = N3.frac (223017860785722510624273727111728141089172089793019582304192391805957930344378428989454504461472606997360649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G030082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P08AtanP5_exact : (q11EdgeS004G030082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G030082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G030082P08AtanP5 = N3.frac (223017860785722510624273727111728141089172089793019582304192391805957930344378428989454504461472606997360649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_947f13020d3de88a
  have hBridge2 : q11EdgeS004G030082P08AtanP4 = N3.frac (75626102077457361482171545185549049198736868268044272392382454880690884716840328379681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_42e32e866455a876
  have hBridge3 : q11EdgeS004G030082P08AtanDown = N3.frac (-54304268077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54304268077 : Int) * (-54304268077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2948953531378681277929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P08AtanDown ^ 2) = (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) := pow_two q11EdgeS004G030082P08AtanDown
  have hBridge10 : (q11EdgeS004G030082P08AtanDown ^ 2) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75626102077457361482171545185549049198736868268044272392382454880690884716840328379681 : Int) * (2948953531378681277929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (223017860785722510624273727111728141089172089793019582304192391805957930344378428989454504461472606997360649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P08AtanP4 * (q11EdgeS004G030082P08AtanDown ^ 2)) = N3.frac (223017860785722510624273727111728141089172089793019582304192391805957930344378428989454504461472606997360649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (223017860785722510624273727111728141089172089793019582304192391805957930344378428989454504461472606997360649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (223017860785722510624273727111728141089172089793019582304192391805957930344378428989454504461472606997360649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P08AtanP4 * (q11EdgeS004G030082P08AtanDown ^ 2)) = q11EdgeS004G030082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P08AtanDown ^ 2) 4 q11EdgeS004G030082P08AtanP4 q11EdgeS004G030082P08AtanP5 q11EdgeS004G030082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9394a074d034e4d0 : q11EdgeS004G030082P08AtanP6 = N3.frac (657669308124575520614966238237443387727149246693053457295513462450188474869866031427505813246422909678717872311989337093416815921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G030082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P08AtanP6_exact : (q11EdgeS004G030082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G030082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G030082P08AtanP6 = N3.frac (657669308124575520614966238237443387727149246693053457295513462450188474869866031427505813246422909678717872311989337093416815921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9394a074d034e4d0
  have hBridge2 : q11EdgeS004G030082P08AtanP5 = N3.frac (223017860785722510624273727111728141089172089793019582304192391805957930344378428989454504461472606997360649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_947f13020d3de88a
  have hBridge3 : q11EdgeS004G030082P08AtanDown = N3.frac (-54304268077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54304268077 : Int) * (-54304268077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2948953531378681277929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082P08AtanDown ^ 2) = (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanDown) := pow_two q11EdgeS004G030082P08AtanDown
  have hBridge10 : (q11EdgeS004G030082P08AtanDown ^ 2) = N3.frac (2948953531378681277929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (223017860785722510624273727111728141089172089793019582304192391805957930344378428989454504461472606997360649 : Int) * (2948953531378681277929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (657669308124575520614966238237443387727149246693053457295513462450188474869866031427505813246422909678717872311989337093416815921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082P08AtanP5 * (q11EdgeS004G030082P08AtanDown ^ 2)) = N3.frac (657669308124575520614966238237443387727149246693053457295513462450188474869866031427505813246422909678717872311989337093416815921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (657669308124575520614966238237443387727149246693053457295513462450188474869866031427505813246422909678717872311989337093416815921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (657669308124575520614966238237443387727149246693053457295513462450188474869866031427505813246422909678717872311989337093416815921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082P08AtanP5 * (q11EdgeS004G030082P08AtanDown ^ 2)) = q11EdgeS004G030082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082P08AtanDown ^ 2) 5 q11EdgeS004G030082P08AtanP5 q11EdgeS004G030082P08AtanP6 q11EdgeS004G030082P08AtanP5_exact hBridge19
def q11EdgeS004G030082P08AtanSeries : QI := ⟨((-7630020765563365780459246889834143319056899248907835793374459833551005388367172944731818156158179954223150392994159382063319763639195278615677176745726326787333 : Rat) / (45045 * 2 ^ 520)), ((-7630020765422746369510507647895961411523588230781300405752196753841862559956913168152149998132610933983053466266408852794304774119289357734266163675047104164603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G030082P08AtanShifted : QI := ⟨((8760760639035319857552166007217269732705175173242401847833708737633125682998786792979214715500059966070352467901665952770257479461581813392616612561769310217643996251855950859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8760760639048730369627909839542105849957428789468011252050304762743048132539244192332163338620715286111439358716880886116385098794202486429816786230192280105663433903698701301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G030082P08AtanPositive : QI := ⟨((8760760639035319857552166007217269732705175173242401847833708737633125682998786792979214715500059966070352467901665952770257479461581813392616612561769310217643996251855950859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8760760639048730369627909839542105849957428789468011252050304762743048132539244192332163338620715286111439358716880886116385098794202486429816786230192280105663433903698701301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G030082P08AtanValue : QI := ⟨((326638387063 : Rat) / 549755813888), ((40829798383 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_bec0aa40c09d5d41 : q11EdgeS004G030082P08AtanSeries.lo = N3.frac (-7630020765563365780459246889834143319056899248907835793374459833551005388367172944731818156158179954223150392994159382063319763639195278615677176745726326787333) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6a7c90dc3e7e0d63 : q11EdgeS004G030082P08AtanSeries.hi = N3.frac (-7630020765422746369510507647895961411523588230781300405752196753841862559956913168152149998132610933983053466266408852794304774119289357734266163675047104164603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P08AtanSeries_exact : atser q11EdgeS004G030082P08AtanRatio = q11EdgeS004G030082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G030082P08AtanRatio q11EdgeS004G030082P08AtanDown q11EdgeS004G030082P08AtanUp q11EdgeS004G030082P08AtanH0 q11EdgeS004G030082P08AtanP6 q11EdgeS004G030082P08AtanSeries
    q11EdgeS004G030082P08AtanDown_exact q11EdgeS004G030082P08AtanUp_exact q11EdgeS004G030082P08AtanH0_exact q11EdgeS004G030082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P08AtanDown = N3.frac (-54304268077) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G030082P08AtanUp = N3.frac (-13576067019) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G030082P08AtanH0 = N3.frac (8940231196931752347954035651968439597737151132183117275659377977952848975580001562615484565509124668257716935893773646652653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9c5f0dbc4a17ca93
  have hBridge7 : q11EdgeS004G030082P08AtanP6 = N3.frac (657669308124575520614966238237443387727149246693053457295513462450188474869866031427505813246422909678717872311989337093416815921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9394a074d034e4d0
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-54304268077 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54304268076 rfl
  have hBridge11 : q11EdgeS004G030082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-54304268077 : Int) * (8940231196931752347954035651968439597737151132183117275659377977952848975580001562615484565509124668257716935893773646652653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-485492711588540459376670134518509616658900297664336062790936768653821706435791231416350175116663373974680753010758507702983542215258281 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanH0) = N3.frac (-485492711588540459376670134518509616658900297664336062790936768653821706435791231416350175116663373974680753010758507702983542215258281) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G030082P08AtanDown) = N3.frac (54304268077) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-54304268077) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (54304268077 : Int) * (657669308124575520614966238237443387727149246693053457295513462450188474869866031427505813246422909678717872311989337093416815921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (35714250414412063183306966499550373706246164423408180678667234474257508198508982659715382674009647348507453279681324742686426763673745653917 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G030082P08AtanDown) * q11EdgeS004G030082P08AtanP6) = N3.frac (35714250414412063183306966499550373706246164423408180678667234474257508198508982659715382674009647348507453279681324742686426763673745653917) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (35714250414412063183306966499550373706246164423408180678667234474257508198508982659715382674009647348507453279681324742686426763673745653917 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (35714250414412063183306966499550373706246164423408180678667234474257508198508982659715382674009647348507453279681324742686426763673745653917 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G030082P08AtanDown) * q11EdgeS004G030082P08AtanP6) / (13 : Rat)) = N3.frac (35714250414412063183306966499550373706246164423408180678667234474257508198508982659715382674009647348507453279681324742686426763673745653917) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-485492711588540459376670134518509616658900297664336062790936768653821706435791231416350175116663373974680753010758507702983542215258281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (35714250414412063183306966499550373706246164423408180678667234474257508198508982659715382674009647348507453279681324742686426763673745653917 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7630020765563365780459246889834143319056899248907835793374459833551005388367172944731818156158179954223150392994159382063319763639195278615677176745726326787333 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanH0) - (((-q11EdgeS004G030082P08AtanDown) * q11EdgeS004G030082P08AtanP6) / (13 : Rat))) = N3.frac (-7630020765563365780459246889834143319056899248907835793374459833551005388367172944731818156158179954223150392994159382063319763639195278615677176745726326787333) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-485492711588540459376670134518509616658900297664336062790936768653821706435791231416350175116663373974680753010758507702983542215258281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (35714250414412063183306966499550373706246164423408180678667234474257508198508982659715382674009647348507453279681324742686426763673745653917 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7630020765563365532959491517958545458739621407023746009088540379332313285203238038127286340490930122395548462107303256906668535447614811798739704486668945142523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanH0) + (((-q11EdgeS004G030082P08AtanDown) * q11EdgeS004G030082P08AtanP6) / (13 : Rat))) = N3.frac (-7630020765563365532959491517958545458739621407023746009088540379332313285203238038127286340490930122395548462107303256906668535447614811798739704486668945142523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-13576067019 : Int) * 1099511627776 - (-54304268077 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G030082P08AtanUp - q11EdgeS004G030082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-7630020765563365532959491517958545458739621407023746009088540379332313285203238038127286340490930122395548462107303256906668535447614811798739704486668945142523 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7630020765422746369510507647895961411523588230781300405752196753841862559956913168152149998132610933983053466266408852794304774119289357734266163675047104164603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanH0) + (((-q11EdgeS004G030082P08AtanDown) * q11EdgeS004G030082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G030082P08AtanUp - q11EdgeS004G030082P08AtanDown)) = N3.frac (-7630020765422746369510507647895961411523588230781300405752196753841862559956913168152149998132610933983053466266408852794304774119289357734266163675047104164603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G030082P08AtanSeries.lo = N3.frac (-7630020765563365780459246889834143319056899248907835793374459833551005388367172944731818156158179954223150392994159382063319763639195278615677176745726326787333) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bec0aa40c09d5d41
  have hBridge53 : q11EdgeS004G030082P08AtanSeries.hi = N3.frac (-7630020765422746369510507647895961411523588230781300405752196753841862559956913168152149998132610933983053466266408852794304774119289357734266163675047104164603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a7c90dc3e7e0d63
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-7630020765563365780459246889834143319056899248907835793374459833551005388367172944731818156158179954223150392994159382063319763639195278615677176745726326787333 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-7630020765563365780459246889834143319056899248907835793374459833551005388367172944731818156158179954223150392994159382063319763639195278615677176745726326787333 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanH0) - (((-q11EdgeS004G030082P08AtanDown) * q11EdgeS004G030082P08AtanP6) / (13 : Rat))) = q11EdgeS004G030082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-7630020765422746369510507647895961411523588230781300405752196753841862559956913168152149998132610933983053466266408852794304774119289357734266163675047104164603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-7630020765422746369510507647895961411523588230781300405752196753841862559956913168152149998132610933983053466266408852794304774119289357734266163675047104164603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G030082P08AtanDown * q11EdgeS004G030082P08AtanH0) + (((-q11EdgeS004G030082P08AtanDown) * q11EdgeS004G030082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G030082P08AtanUp - q11EdgeS004G030082P08AtanDown)) = q11EdgeS004G030082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b32193d3f7177cb7 : q11EdgeS004G030082P08AtanShifted.lo = N3.frac (8760760639035319857552166007217269732705175173242401847833708737633125682998786792979214715500059966070352467901665952770257479461581813392616612561769310217643996251855950859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f391ecda2c76622c : q11EdgeS004G030082P08AtanShifted.hi = N3.frac (8760760639048730369627909839542105849957428789468011252050304762743048132539244192332163338620715286111439358716880886116385098794202486429816786230192280105663433903698701301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P08AtanShifted_exact : atanS q11EdgeS004G030082P08AtanReduced = q11EdgeS004G030082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G030082P08AtanReduced q11EdgeS004G030082P08AtanRatio q11EdgeS004G030082P08AtanIndex q11EdgeS004G030082P08AtanSeries q11EdgeS004G030082P08AtanShifted
    q11EdgeS004G030082P08AtanIndex_exact q11EdgeS004G030082P08AtanRatio_exact q11EdgeS004G030082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G030082P08AtanSeries.lo = N3.frac (-7630020765563365780459246889834143319056899248907835793374459833551005388367172944731818156158179954223150392994159382063319763639195278615677176745726326787333) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bec0aa40c09d5d41
  have hBridge9 : q11EdgeS004G030082P08AtanSeries.hi = N3.frac (-7630020765422746369510507647895961411523588230781300405752196753841862559956913168152149998132610933983053466266408852794304774119289357734266163675047104164603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a7c90dc3e7e0d63
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-7630020765563365780459246889834143319056899248907835793374459833551005388367172944731818156158179954223150392994159382063319763639195278615677176745726326787333 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8760760639035319857552166007217269732705175173242401847833708737633125682998786792979214715500059966070352467901665952770257479461581813392616612561769310217643996251855950859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G030082P08AtanSeries.lo) = N3.frac (8760760639035319857552166007217269732705175173242401847833708737633125682998786792979214715500059966070352467901665952770257479461581813392616612561769310217643996251855950859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-7630020765422746369510507647895961411523588230781300405752196753841862559956913168152149998132610933983053466266408852794304774119289357734266163675047104164603 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8760760639048730369627909839542105849957428789468011252050304762743048132539244192332163338620715286111439358716880886116385098794202486429816786230192280105663433903698701301 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G030082P08AtanSeries.hi) = N3.frac (8760760639048730369627909839542105849957428789468011252050304762743048132539244192332163338620715286111439358716880886116385098794202486429816786230192280105663433903698701301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G030082P08AtanShifted.lo = N3.frac (8760760639035319857552166007217269732705175173242401847833708737633125682998786792979214715500059966070352467901665952770257479461581813392616612561769310217643996251855950859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b32193d3f7177cb7
  have hBridge21 : q11EdgeS004G030082P08AtanShifted.hi = N3.frac (8760760639048730369627909839542105849957428789468011252050304762743048132539244192332163338620715286111439358716880886116385098794202486429816786230192280105663433903698701301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f391ecda2c76622c
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8760760639035319857552166007217269732705175173242401847833708737633125682998786792979214715500059966070352467901665952770257479461581813392616612561769310217643996251855950859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8760760639035319857552166007217269732705175173242401847833708737633125682998786792979214715500059966070352467901665952770257479461581813392616612561769310217643996251855950859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G030082P08AtanSeries.lo) = q11EdgeS004G030082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (8760760639048730369627909839542105849957428789468011252050304762743048132539244192332163338620715286111439358716880886116385098794202486429816786230192280105663433903698701301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8760760639048730369627909839542105849957428789468011252050304762743048132539244192332163338620715286111439358716880886116385098794202486429816786230192280105663433903698701301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G030082P08AtanSeries.hi) = q11EdgeS004G030082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G030082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_958b3b59da92daf8 : q11EdgeS004G030082P08AtanPositive.lo = N3.frac (8760760639035319857552166007217269732705175173242401847833708737633125682998786792979214715500059966070352467901665952770257479461581813392616612561769310217643996251855950859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9eacb23873d2edcf : q11EdgeS004G030082P08AtanPositive.hi = N3.frac (8760760639048730369627909839542105849957428789468011252050304762743048132539244192332163338620715286111439358716880886116385098794202486429816786230192280105663433903698701301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G030082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082P08AtanPositive_exact : atanP q11EdgeS004G030082P08AtanMagnitude = q11EdgeS004G030082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G030082P08AtanMagnitude q11EdgeS004G030082P08AtanReduced q11EdgeS004G030082P08AtanShifted q11EdgeS004G030082P08AtanPositive
    q11EdgeS004G030082P08AtanReduced_exact q11EdgeS004G030082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P08AtanMagnitude = N3.frac (3953375257072540097399) (5851776678550000000000) := rfl
  have hInt5 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (3953375257072540097399 : Int) * 1 ≤ (1 : Int) * 5851776678550000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1898401421477459902601 rfl
  have hBridge8 : q11EdgeS004G030082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082P08AtanShifted.lo = N3.frac (8760760639035319857552166007217269732705175173242401847833708737633125682998786792979214715500059966070352467901665952770257479461581813392616612561769310217643996251855950859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b32193d3f7177cb7
  have hBridge10 : q11EdgeS004G030082P08AtanShifted.hi = N3.frac (8760760639048730369627909839542105849957428789468011252050304762743048132539244192332163338620715286111439358716880886116385098794202486429816786230192280105663433903698701301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f391ecda2c76622c
  have hBridge11 : q11EdgeS004G030082P08AtanPositive.lo = N3.frac (8760760639035319857552166007217269732705175173242401847833708737633125682998786792979214715500059966070352467901665952770257479461581813392616612561769310217643996251855950859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_958b3b59da92daf8
  have hBridge12 : q11EdgeS004G030082P08AtanPositive.hi = N3.frac (8760760639048730369627909839542105849957428789468011252050304762743048132539244192332163338620715286111439358716880886116385098794202486429816786230192280105663433903698701301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9eacb23873d2edcf
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (8760760639035319857552166007217269732705175173242401847833708737633125682998786792979214715500059966070352467901665952770257479461581813392616612561769310217643996251855950859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8760760639035319857552166007217269732705175173242401847833708737633125682998786792979214715500059966070352467901665952770257479461581813392616612561769310217643996251855950859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G030082P08AtanShifted.lo = q11EdgeS004G030082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (8760760639048730369627909839542105849957428789468011252050304762743048132539244192332163338620715286111439358716880886116385098794202486429816786230192280105663433903698701301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8760760639048730369627909839542105849957428789468011252050304762743048132539244192332163338620715286111439358716880886116385098794202486429816786230192280105663433903698701301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G030082P08AtanShifted.hi = q11EdgeS004G030082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G030082P08AtanValue_exact : atanI q11EdgeS004G030082P08AtanArgument = q11EdgeS004G030082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G030082P08AtanArgument q11EdgeS004G030082P08AtanMagnitude q11EdgeS004G030082P08AtanPositive q11EdgeS004G030082P08AtanValue
    q11EdgeS004G030082P08AtanMagnitude_exact q11EdgeS004G030082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P08AtanArgument = N3.frac (3953375257072540097399) (5851776678550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt7 : (0 : Int) * 5851776678550000000000 ≤ (3953375257072540097399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3953375257072540097399 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G030082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082P08AtanPositive.lo = N3.frac (8760760639035319857552166007217269732705175173242401847833708737633125682998786792979214715500059966070352467901665952770257479461581813392616612561769310217643996251855950859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_958b3b59da92daf8
  have hBridge10 : q11EdgeS004G030082P08AtanPositive.hi = N3.frac (8760760639048730369627909839542105849957428789468011252050304762743048132539244192332163338620715286111439358716880886116385098794202486429816786230192280105663433903698701301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9eacb23873d2edcf
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (653276774126 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (8760760639035319857552166007217269732705175173242401847833708737633125682998786792979214715500059966070352467901665952770257479461581813392616612561769310217643996251855950859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12801513088262931459513659744807215429572463290815645068575759914541518891803202251996935043371606967010863107330664001239111822468914565586707442286482962551779390051355459584 rfl
  have hInt13 : (8760760639035319857552166007217269732705175173242401847833708737633125682998786792979214715500059966070352467901665952770257479461581813392616612561769310217643996251855950859 : Int) * 1099511627776 < ((653276774126 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1943474905005239593960753244552704951587400805585340275651726053047515794101654280474755087510428308875305961321930338621907309642026187422010910239861229448220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS004G030082P08AtanPositive.lo) = N3.frac (653276774126) 1099511627776 := root129_rdn_cert (653276774126 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((653276774128 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (8760760639048730369627909839542105849957428789468011252050304762743048132539244192332163338620715286111439358716880886116385098794202486429816786230192280105663433903698701301 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12801539056705566091512212427908265029014800482177713366770475770306022536042575472214924698699254211616449029382190820019535677438610564295622002204623103857545094519718936575 rfl
  have hInt17 : (8760760639048730369627909839542105849957428789468011252050304762743048132539244192332163338620715286111439358716880886116385098794202486429816786230192280105663433903698701301 : Int) * 1099511627776 ≤ (653276774128 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1943448936562604961962200561451655352145063614223271977457010197283012149862281060256765432182781064269720039270403519841483454672330188713096350321721088142454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS004G030082P08AtanPositive.hi) = N3.frac (653276774128) 1099511627776 := root129_rup_cert (653276774128 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G030082P08AtanValue.lo = N3.frac (326638387063) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G030082P08AtanValue.hi = N3.frac (40829798383) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (653276774126 : Int) * 549755813888 = (326638387063 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G030082P08AtanPositive.lo) = q11EdgeS004G030082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (653276774128 : Int) * 68719476736 = (40829798383 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G030082P08AtanPositive.hi) = q11EdgeS004G030082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G030082P08 : EV := ⟨⟨((-5032571101 : Rat) / 1099511627776), ((-5032571097 : Rat) / 1099511627776)⟩, ⟨((7781594497 : Rat) / 68719476736), ((62252755977 : Rat) / 549755813888)⟩, ⟨((326638387063 : Rat) / 549755813888), ((40829798383 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS004G030082P08AtU_exact : edge q11EdgeS004G030082P08U q11EdgeS004G030082Y = q11EdgeS004G030082P08 := by
  refine q11Edge082_exact q11EdgeS004G030082P08U q11EdgeS004G030082Y q11EdgeS004G030082P08LogArgument q11EdgeS004G030082P08AtanArgument q11EdgeS004G030082P08LogValue q11EdgeS004G030082P08AtanValue q11EdgeS004G030082P08
    q11EdgeS004G030082P08LogArgument_exact q11EdgeS004G030082P08AtanArgument_exact q11EdgeS004G030082P08LogValue_exact q11EdgeS004G030082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082P08U = N3.frac (3953375257072540097399) (6305973962953478005000) := rfl
  have hBridge5 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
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
  have hInt17 : 0 < (6305973962953478005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6305973962953478004999 rfl
  have hInt18 : (0 : Int) * 6305973962953478005000 ≤ (3953375257072540097399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3953375257072540097399 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G030082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1261194792590695601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261194792590695600 rfl
  have hInt22 : (0 : Int) * 1261194792590695601 ≤ (1170355335710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1170355335710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G030082P08LogValue.lo = N3.frac (7781594497) (34359738368) := rfl
  have hBridge25 : q11EdgeS004G030082P08LogValue.hi = N3.frac (62252755977) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (7781594497 : Int) * (68719476736 : Int) = (7781594497 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P08LogValue.lo) = N3.frac (7781594497) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (62252755977 : Int) * (549755813888 : Int) = (62252755977 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P08LogValue.hi) = N3.frac (62252755977) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G030082P08AtanValue.lo = N3.frac (326638387063) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G030082P08AtanValue.hi = N3.frac (40829798383) (68719476736) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((7781594497 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-60937882239 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P08LogValue.lo) - (1 : Rat)) = N3.frac (-60937882239) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (433343231045003257614885191680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3953375257072540097399 : Int) * (-60937882239 : Int) * (433343231045003257614885191680000 : Int) = (-240910315862062800335905852196361 : Int) * 6305973962953478005000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS004G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P08LogValue.lo) - (1 : Rat))) = N3.frac (-240910315862062800335905852196361) (433343231045003257614885191680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5416790388062540720186064896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1170355335710000000 : Int) * (326638387063 : Int) * (5416790388062540720186064896 : Int) = (2986585774585080358747890625 : Int) * 1261194792590695601 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G030082Y * q11EdgeS004G030082P08AtanValue.lo) = N3.frac (2986585774585080358747890625) (5416790388062540720186064896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (433343231045003257614885191680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5416790388062540720186064896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (433343231045003257614885191680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-240910315862062800335905852196361 : Int) * 5416790388062540720186064896 + (2986585774585080358747890625 : Int) * 433343231045003257614885191680000) * (433343231045003257614885191680000 : Int) = (-1983453895256371636074602196361 : Int) * 433343231045003257614885191680000 * 5416790388062540720186064896 := rfl
  have hBridge57 : ((q11EdgeS004G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P08AtanValue.lo)) = N3.frac (-1983453895256371636074602196361) (433343231045003257614885191680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((62252755977 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-487503057911 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P08LogValue.hi) - (1 : Rat)) = N3.frac (-487503057911) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3466745848360026060919081533440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3953375257072540097399 : Int) * (-487503057911 : Int) * (3466745848360026060919081533440000 : Int) = (-1927282526892549027430174277473489 : Int) * 6305973962953478005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P08LogValue.hi) - (1 : Rat))) = N3.frac (-1927282526892549027430174277473489) (3466745848360026060919081533440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (677098798507817590023258112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1170355335710000000 : Int) * (40829798383 : Int) * (677098798507817590023258112 : Int) = (373323221824277969976015625 : Int) * 1261194792590695601 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS004G030082Y * q11EdgeS004G030082P08AtanValue.hi) = N3.frac (373323221824277969976015625) (677098798507817590023258112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3466745848360026060919081533440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (677098798507817590023258112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3466745848360026060919081533440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1927282526892549027430174277473489 : Int) * 677098798507817590023258112 + (373323221824277969976015625 : Int) * 3466745848360026060919081533440000) * (3466745848360026060919081533440000 : Int) = (-15867631152245821152974277473489 : Int) * 3466745848360026060919081533440000 * 677098798507817590023258112 := rfl
  have hBridge77 : ((q11EdgeS004G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P08AtanValue.hi)) = N3.frac (-15867631152245821152974277473489) (3466745848360026060919081533440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (433343231045003257614885191680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-5032571101 : Int) * 433343231045003257614885191680000 ≤ (-1983453895256371636074602196361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 379068442307547259189065745956864 rfl
  have hInt80 : (-1983453895256371636074602196361 : Int) * 1099511627776 < ((-5032571101 : Int)+1) * 433343231045003257614885191680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54274788737455998425819445723135 rfl
  have hBridge81 : (rdn ((q11EdgeS004G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P08AtanValue.lo))) = N3.frac (-5032571101) 1099511627776 := root129_rdn_cert (-5032571101 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3466745848360026060919081533440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-5032571097 : Int)-1) * 3466745848360026060919081533440000 < (-15867631152245821152974277473489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3413188558707636113162285441089535 rfl
  have hInt84 : (-15867631152245821152974277473489 : Int) * 1099511627776 ≤ (-5032571097 : Int) * 3466745848360026060919081533440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53557289652389947756796092350464 rfl
  have hBridge85 : (rup ((q11EdgeS004G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P08AtanValue.hi))) = N3.frac (-5032571097) 1099511627776 := root129_rup_cert (-5032571097 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G030082P08.g.lo = N3.frac (-5032571101) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-5032571101 : Int) * 1099511627776 = (-5032571101 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P08AtanValue.lo))) = q11EdgeS004G030082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G030082P08.g.hi = N3.frac (-5032571097) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-5032571097 : Int) * 1099511627776 = (-5032571097 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082P08AtanValue.hi))) = q11EdgeS004G030082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G030082P08.l.lo = N3.frac (7781594497) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7781594497 : Int) * 68719476736 = (7781594497 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P08LogValue.lo) = q11EdgeS004G030082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G030082P08.l.hi = N3.frac (62252755977) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (62252755977 : Int) * 549755813888 = (62252755977 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082P08LogValue.hi) = q11EdgeS004G030082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G030082P08.a.lo = N3.frac (326638387063) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (326638387063 : Int) * 549755813888 = (326638387063 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G030082P08AtanValue.lo = q11EdgeS004G030082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G030082P08.a.hi = N3.frac (40829798383) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (40829798383 : Int) * 68719476736 = (40829798383 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS004G030082P08AtanValue.hi = q11EdgeS004G030082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G030082P08_exact : edge (q11EdgeS004G030082X - pinnedEdge 8) q11EdgeS004G030082Y = q11EdgeS004G030082P08 := by
  rw [q11EdgeS004G030082P08U_exact]
  exact q11EdgeS004G030082P08AtU_exact

end Li2Lean.P0.Q11Data
end
