/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G029.Coordinates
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
def q11EdgeS004G029082P03U : Rat := ((124291106851273907199 : Rat) / 97321037343557911250)
def q11EdgeS004G029082P03LogArgument : Rat := ((23312805760545415905493424890851664025601 : Rat) / 9471384309626193502839970882462876562500)
def q11EdgeS004G029082P03AtanArgument : Rat := ((41430368950424635733 : Rat) / 29560721909375000000)
theorem q11EdgeS004G029082P03U_exact : q11EdgeS004G029082X - pinnedEdge 3 = q11EdgeS004G029082P03U := by
  have hBridge1 : q11EdgeS004G029082X = N3.frac (740467020763990406921) (389284149374231645000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97321037343557911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((740467020763990406921 : Int) * 32 - (20 : Int) * 389284149374231645000) * (97321037343557911250 : Int) = (124291106851273907199 : Int) * 389284149374231645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G029082X - pinnedEdge 3) = N3.frac (124291106851273907199) (97321037343557911250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G029082P03U = N3.frac (124291106851273907199) (97321037343557911250) := rfl
  have hInt9 : (97321037343557911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (97321037343557911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (124291106851273907199 : Int) * 97321037343557911250 = (124291106851273907199 : Int) * 97321037343557911250 := rfl
  have hBridge12 : (q11EdgeS004G029082X - pinnedEdge 3) = q11EdgeS004G029082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G029082P03LogArgument_exact : q11EdgeS004G029082P03U ^ 2 + q11EdgeS004G029082Y ^ 2 = q11EdgeS004G029082P03LogArgument := by
  have hBridge1 : q11EdgeS004G029082P03U = N3.frac (124291106851273907199) (97321037343557911250) := rfl
  have hInt2 : (97321037343557911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (97321037343557911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (9471384309626193502839970882462876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124291106851273907199 : Int) * (124291106851273907199 : Int) * (9471384309626193502839970882462876562500 : Int) = (15448279242314787594077409265851664025601 : Int) * 97321037343557911250 * 97321037343557911250 := rfl
  have hBridge6 : (q11EdgeS004G029082P03U * q11EdgeS004G029082P03U) = N3.frac (15448279242314787594077409265851664025601) (9471384309626193502839970882462876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P03U ^ 2) = (q11EdgeS004G029082P03U * q11EdgeS004G029082P03U) := pow_two q11EdgeS004G029082P03U
  have hBridge8 : (q11EdgeS004G029082P03U ^ 2) = N3.frac (15448279242314787594077409265851664025601) (9471384309626193502839970882462876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt10 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6061685958160763841817581364776241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70945732582500000 : Int) * (70945732582500000 : Int) * (6061685958160763841817581364776241 : Int) = (5033296971667602119306250000000000 : Int) * 77856829874846329 * 77856829874846329 := rfl
  have hBridge14 : (q11EdgeS004G029082Y * q11EdgeS004G029082Y) = N3.frac (5033296971667602119306250000000000) (6061685958160763841817581364776241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G029082Y ^ 2) = (q11EdgeS004G029082Y * q11EdgeS004G029082Y) := pow_two q11EdgeS004G029082Y
  have hBridge16 : (q11EdgeS004G029082Y ^ 2) = N3.frac (5033296971667602119306250000000000) (6061685958160763841817581364776241) := hBridge15.trans hBridge14
  have hInt17 : (9471384309626193502839970882462876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6061685958160763841817581364776241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9471384309626193502839970882462876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((15448279242314787594077409265851664025601 : Int) * 6061685958160763841817581364776241 + (5033296971667602119306250000000000 : Int) * 9471384309626193502839970882462876562500) * (9471384309626193502839970882462876562500 : Int) = (23312805760545415905493424890851664025601 : Int) * 9471384309626193502839970882462876562500 * 6061685958160763841817581364776241 := rfl
  have hBridge21 : ((q11EdgeS004G029082P03U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = N3.frac (23312805760545415905493424890851664025601) (9471384309626193502839970882462876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G029082P03LogArgument = N3.frac (23312805760545415905493424890851664025601) (9471384309626193502839970882462876562500) := rfl
  have hInt23 : (9471384309626193502839970882462876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9471384309626193502839970882462876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23312805760545415905493424890851664025601 : Int) * 9471384309626193502839970882462876562500 = (23312805760545415905493424890851664025601 : Int) * 9471384309626193502839970882462876562500 := rfl
  have hBridge26 : ((q11EdgeS004G029082P03U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = q11EdgeS004G029082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G029082P03AtanArgument_exact : q11EdgeS004G029082P03U / q11EdgeS004G029082Y = q11EdgeS004G029082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G029082P03U = N3.frac (124291106851273907199) (97321037343557911250) := rfl
  have hBridge2 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt3 : (97321037343557911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29560721909375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70945732582500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124291106851273907199 : Int) * 77856829874846329 * (29560721909375000000 : Int) = (41430368950424635733 : Int) * 97321037343557911250 * (70945732582500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G029082P03U / q11EdgeS004G029082Y) = N3.frac (41430368950424635733) (29560721909375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G029082P03AtanArgument = N3.frac (41430368950424635733) (29560721909375000000) := rfl
  have hInt10 : (29560721909375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29560721909375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (41430368950424635733 : Int) * 29560721909375000000 = (41430368950424635733 : Int) * 29560721909375000000 := rfl
  have hBridge13 : (q11EdgeS004G029082P03U / q11EdgeS004G029082Y) = q11EdgeS004G029082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G029082P03LogK : Int := 1
def q11EdgeS004G029082P03LogDown : Rat := ((676582751049 : Rat) / 549755813888)
def q11EdgeS004G029082P03LogUp : Rat := ((1353165502099 : Rat) / 1099511627776)
def q11EdgeS004G029082P03LogY : Rat := ((126826937161 : Rat) / 1226338564937)
theorem q11EdgeS004G029082P03LogK_exact : logRed q11EdgeS004G029082P03LogArgument = q11EdgeS004G029082P03LogK := by
  have hBridge1 : q11EdgeS004G029082P03LogArgument = N3.frac (23312805760545415905493424890851664025601) (9471384309626193502839970882462876562500) := rfl
  have hInt2 : (9471384309626193502839970882462876562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2690269468568744781512456259381490959401 : Int) * 23312805760545415905493424890851664025601 + (-6621812346958199242883614396896977153642 : Int) * 9471384309626193502839970882462876562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G029082P03LogArgument.num = (23312805760545415905493424890851664025601 : Int) ∧ q11EdgeS004G029082P03LogArgument.den = (9471384309626193502839970882462876562500 : Nat) := N3.canonical hInt2 (2690269468568744781512456259381490959401) (-6621812346958199242883614396896977153642) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 23312805760545415905493424890851664025601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23312805760545415905493424890851664025601 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23312805760545415905493424890851664025601 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 9471384309626193502839970882462876562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (9471384309626193502839970882462876562500 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 9471384309626193502839970882462876562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (9471384309626193502839970882462876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37885537238504774011359883529851506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23312805760545415905493424890851664025601 : Int) * 1 * (37885537238504774011359883529851506250000 : Int) = (23312805760545415905493424890851664025601 : Int) * 9471384309626193502839970882462876562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G029082P03LogArgument / pow2z (2 : Int)) = N3.frac (23312805760545415905493424890851664025601) (37885537238504774011359883529851506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (37885537238504774011359883529851506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37885537238504774011359883529851506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23312805760545415905493424890851664025601 : Int) * 3 ≤ (4 : Int) * 37885537238504774011359883529851506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81603731672382848328959259446851032923197 rfl
  have hBridge42 : (q11EdgeS004G029082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (37885537238504774011359883529851506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37885537238504774011359883529851506249999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (23312805760545415905493424890851664025601 : Int) * 3 < (2 : Int) * 37885537238504774011359883529851506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5832657195373300306239492387148020423196 rfl
  have hBridge46 : (q11EdgeS004G029082P03LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G029082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G029082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23312805760545415905493424890851664025601 : Int) - (Nat.log2 9471384309626193502839970882462876562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G029082P03LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS004G029082P03LogDown_exact : rdn (q11EdgeS004G029082P03LogArgument / pow2z q11EdgeS004G029082P03LogK) = q11EdgeS004G029082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G029082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G029082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P03LogArgument = N3.frac (23312805760545415905493424890851664025601) (9471384309626193502839970882462876562500) := rfl
  have hInt10 : (9471384309626193502839970882462876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18942768619252387005679941764925753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23312805760545415905493424890851664025601 : Int) * 1 * (18942768619252387005679941764925753125000 : Int) = (23312805760545415905493424890851664025601 : Int) * 9471384309626193502839970882462876562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P03LogArgument / pow2z q11EdgeS004G029082P03LogK) = N3.frac (23312805760545415905493424890851664025601) (18942768619252387005679941764925753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (18942768619252387005679941764925753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1353165502098 : Int) * 18942768619252387005679941764925753125000 ≤ (23312805760545415905493424890851664025601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6105467898087405982351230665398890443376 rfl
  have hInt18 : (23312805760545415905493424890851664025601 : Int) * 1099511627776 < ((1353165502098 : Int)+1) * 18942768619252387005679941764925753125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12837300721164981023328711099526862681623 rfl
  have hBridge19 : (rdn (q11EdgeS004G029082P03LogArgument / pow2z q11EdgeS004G029082P03LogK)) = N3.frac (1353165502098) 1099511627776 := root129_rdn_cert (1353165502098 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082P03LogDown = N3.frac (676582751049) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1353165502098 : Int) * 549755813888 = (676582751049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G029082P03LogArgument / pow2z q11EdgeS004G029082P03LogK)) = q11EdgeS004G029082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082P03LogUp_exact : rup (q11EdgeS004G029082P03LogArgument / pow2z q11EdgeS004G029082P03LogK) = q11EdgeS004G029082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G029082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G029082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P03LogArgument = N3.frac (23312805760545415905493424890851664025601) (9471384309626193502839970882462876562500) := rfl
  have hInt10 : (9471384309626193502839970882462876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18942768619252387005679941764925753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23312805760545415905493424890851664025601 : Int) * 1 * (18942768619252387005679941764925753125000 : Int) = (23312805760545415905493424890851664025601 : Int) * 9471384309626193502839970882462876562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P03LogArgument / pow2z q11EdgeS004G029082P03LogK) = N3.frac (23312805760545415905493424890851664025601) (18942768619252387005679941764925753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (18942768619252387005679941764925753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1353165502099 : Int)-1) * 18942768619252387005679941764925753125000 < (23312805760545415905493424890851664025601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6105467898087405982351230665398890443375 rfl
  have hInt18 : (23312805760545415905493424890851664025601 : Int) * 1099511627776 ≤ (1353165502099 : Int) * 18942768619252387005679941764925753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12837300721164981023328711099526862681624 rfl
  have hBridge19 : (rup (q11EdgeS004G029082P03LogArgument / pow2z q11EdgeS004G029082P03LogK)) = N3.frac (1353165502099) 1099511627776 := root129_rup_cert (1353165502099 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082P03LogUp = N3.frac (1353165502099) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1353165502099 : Int) * 1099511627776 = (1353165502099 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G029082P03LogArgument / pow2z q11EdgeS004G029082P03LogK)) = q11EdgeS004G029082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082P03LogY_exact : logCoordinate q11EdgeS004G029082P03LogDown = q11EdgeS004G029082P03LogY := by
  have hBridge1 : q11EdgeS004G029082P03LogDown = N3.frac (676582751049) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((676582751049 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (126826937161 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G029082P03LogDown - (1 : Rat)) = N3.frac (126826937161) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((676582751049 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1226338564937 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G029082P03LogDown + (1 : Rat)) = N3.frac (1226338564937) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (126826937161 : Int) * 549755813888 * (1226338564937 : Int) = (126826937161 : Int) * 549755813888 * (1226338564937 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G029082P03LogDown - (1 : Rat)) / (q11EdgeS004G029082P03LogDown + (1 : Rat))) = N3.frac (126826937161) (1226338564937) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G029082P03LogDown = ((q11EdgeS004G029082P03LogDown - (1 : Rat)) / (q11EdgeS004G029082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G029082P03LogDown = N3.frac (126826937161) (1226338564937) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G029082P03LogY = N3.frac (126826937161) (1226338564937) := rfl
  have hInt23 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126826937161 : Int) * 1226338564937 = (126826937161 : Int) * 1226338564937 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G029082P03LogDown = q11EdgeS004G029082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G029082P03LogH0 : Rat := ((26752394315955797946891146561691810203086581408969511105871834327889153511445569887063477777141281088807380248401224253452332 : Rat) / 26656743756683368887475023171497006974632597196378186831920568755384343543214221321018172843727496490684150791431593103541785)
def q11EdgeS004G029082P03LogH1 : Rat := ((5946542193534091303909257880304746063535951098511796500139848402889261898360855953689137646993459107 : Rat) / 17725003336119642506920180723733483021328851676516227191601694796611521440237307376151317295286360265)
def q11EdgeS004G029082P03LogH2 : Rat := ((2375354501707249490719551584143760103604874788989883316702830687806887977312 : Rat) / 11785976041679225392227607140428745729953101159682966050053201802364582104185)
def q11EdgeS004G029082P03LogH3 : Rat := ((225790638464037876914179825636932887879823057442895 : Rat) / 1567381721976552351124899508070086689894288264341973)
def q11EdgeS004G029082P03LogH4 : Rat := ((16687734682275908408612948 : Rat) / 148886721309322316015582931)
def q11EdgeS004G029082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082P03LogP1 : Rat := ((16085071989640242739921 : Rat) / 1503906275851740565813969)
def q11EdgeS004G029082P03LogP2 : Rat := ((258729540911909117245537689111759549247086241 : Rat) / 2261734086546251588924818914964050057567515532961)
def q11EdgeS004G029082P03LogP3 : Rat := ((4161683291414628568491858276499577298685356557567693776563620526961 : Rat) / 3401436087064711512908400329128065145729610724295228297273651313813732209)
def q11EdgeS004G029082P03LogP4 : Rat := ((66940975340487253685066304828632917131151025463318221610431082045585992777582228491510081 : Rat) / 5115441078245207072704236861106344306299812893655476822973072091374176461828948737706007877427521)
def q11EdgeS004G029082P03LogP5 : Rat := ((1076750407408469735326174702589282235553674530245424744862323164710603542560250936092924691319502593946232643601 : Rat) / 7693143941322761583686875374169410382289349840224584944277220420024341570913195186441031123730879218090664009071166840849)
def q11EdgeS004G029082P03LogP6 : Rat := ((17319607818039696252099548167506305234933389444093071560696229321377428484615726266089676047979241798330099173234867887883795327895521 : Rat) / 11569767454386095719506185989780650124766764356549298332826264636659681360929166552617847342638377428574986758074185144106217890508640941964019681)
theorem q11EdgeS004G029082P03LogH6_exact : hsum (q11EdgeS004G029082P03LogY ^ 2) 6 0 = q11EdgeS004G029082P03LogH6 := by
  have hBridge1 : q11EdgeS004G029082P03LogY = N3.frac (126826937161) (1226338564937) := rfl
  have hInt2 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (126826937161 : Int) * (126826937161 : Int) * (1503906275851740565813969 : Int) = (16085071989640242739921 : Int) * 1226338564937 * 1226338564937 := rfl
  have hBridge6 : (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) = N3.frac (16085071989640242739921) (1503906275851740565813969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P03LogY ^ 2) = (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) := pow_two q11EdgeS004G029082P03LogY
  have hBridge8 : (q11EdgeS004G029082P03LogY ^ 2) = N3.frac (16085071989640242739921) (1503906275851740565813969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G029082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G029082P03LogH5_exact : hsum (q11EdgeS004G029082P03LogY ^ 2) 5 1 = q11EdgeS004G029082P03LogH5 := by
  have hBridge1 : q11EdgeS004G029082P03LogY = N3.frac (126826937161) (1226338564937) := rfl
  have hInt2 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (126826937161 : Int) * (126826937161 : Int) * (1503906275851740565813969 : Int) = (16085071989640242739921 : Int) * 1226338564937 * 1226338564937 := rfl
  have hBridge6 : (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) = N3.frac (16085071989640242739921) (1503906275851740565813969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P03LogY ^ 2) = (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) := pow_two q11EdgeS004G029082P03LogY
  have hBridge8 : (q11EdgeS004G029082P03LogY ^ 2) = N3.frac (16085071989640242739921) (1503906275851740565813969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16085071989640242739921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1503906275851740565813969 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G029082P03LogY ^ 2) * q11EdgeS004G029082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082P03LogY ^ 2) * q11EdgeS004G029082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082P03LogY ^ 2) * q11EdgeS004G029082P03LogH6)) = q11EdgeS004G029082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P03LogY ^ 2) 5 0 q11EdgeS004G029082P03LogH6 q11EdgeS004G029082P03LogH5 q11EdgeS004G029082P03LogH6_exact hBridge32
theorem q11EdgeS004G029082P03LogH4_exact : hsum (q11EdgeS004G029082P03LogY ^ 2) 4 2 = q11EdgeS004G029082P03LogH4 := by
  have hBridge1 : q11EdgeS004G029082P03LogY = N3.frac (126826937161) (1226338564937) := rfl
  have hInt2 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (126826937161 : Int) * (126826937161 : Int) * (1503906275851740565813969 : Int) = (16085071989640242739921 : Int) * 1226338564937 * 1226338564937 := rfl
  have hBridge6 : (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) = N3.frac (16085071989640242739921) (1503906275851740565813969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P03LogY ^ 2) = (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) := pow_two q11EdgeS004G029082P03LogY
  have hBridge8 : (q11EdgeS004G029082P03LogY ^ 2) = N3.frac (16085071989640242739921) (1503906275851740565813969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P03LogH4 = N3.frac (16687734682275908408612948) (148886721309322316015582931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16542969034369146223953659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16085071989640242739921 : Int) * (1 : Int) * (16542969034369146223953659 : Int) = (16085071989640242739921 : Int) * 1503906275851740565813969 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G029082P03LogY ^ 2) * q11EdgeS004G029082P03LogH5) = N3.frac (16085071989640242739921) (16542969034369146223953659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16542969034369146223953659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (148886721309322316015582931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16542969034369146223953659 + (16085071989640242739921 : Int) * 9) * (148886721309322316015582931 : Int) = (16687734682275908408612948 : Int) * 9 * 16542969034369146223953659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082P03LogY ^ 2) * q11EdgeS004G029082P03LogH5)) = N3.frac (16687734682275908408612948) (148886721309322316015582931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (148886721309322316015582931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148886721309322316015582931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16687734682275908408612948 : Int) * 148886721309322316015582931 = (16687734682275908408612948 : Int) * 148886721309322316015582931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082P03LogY ^ 2) * q11EdgeS004G029082P03LogH5)) = q11EdgeS004G029082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P03LogY ^ 2) 4 1 q11EdgeS004G029082P03LogH5 q11EdgeS004G029082P03LogH4 q11EdgeS004G029082P03LogH5_exact hBridge32
theorem q11EdgeS004G029082P03LogH3_exact : hsum (q11EdgeS004G029082P03LogY ^ 2) 3 3 = q11EdgeS004G029082P03LogH3 := by
  have hBridge1 : q11EdgeS004G029082P03LogY = N3.frac (126826937161) (1226338564937) := rfl
  have hInt2 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (126826937161 : Int) * (126826937161 : Int) * (1503906275851740565813969 : Int) = (16085071989640242739921 : Int) * 1226338564937 * 1226338564937 := rfl
  have hBridge6 : (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) = N3.frac (16085071989640242739921) (1503906275851740565813969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P03LogY ^ 2) = (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) := pow_two q11EdgeS004G029082P03LogY
  have hBridge8 : (q11EdgeS004G029082P03LogY ^ 2) = N3.frac (16085071989640242739921) (1503906275851740565813969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P03LogH3 = N3.frac (225790638464037876914179825636932887879823057442895) (1567381721976552351124899508070086689894288264341973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P03LogH4 = N3.frac (16687734682275908408612948) (148886721309322316015582931) := rfl
  have hInt19 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (148886721309322316015582931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223911674568078907303557072581440955699184037763139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16085071989640242739921 : Int) * (16687734682275908408612948 : Int) * (223911674568078907303557072581440955699184037763139 : Int) = (268423413708424230088964722213133168662717097108 : Int) * 1503906275851740565813969 * 148886721309322316015582931 := rfl
  have hBridge23 : ((q11EdgeS004G029082P03LogY ^ 2) * q11EdgeS004G029082P03LogH4) = N3.frac (268423413708424230088964722213133168662717097108) (223911674568078907303557072581440955699184037763139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (223911674568078907303557072581440955699184037763139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1567381721976552351124899508070086689894288264341973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 223911674568078907303557072581440955699184037763139 + (268423413708424230088964722213133168662717097108 : Int) * 7) * (1567381721976552351124899508070086689894288264341973 : Int) = (225790638464037876914179825636932887879823057442895 : Int) * 7 * 223911674568078907303557072581440955699184037763139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082P03LogY ^ 2) * q11EdgeS004G029082P03LogH4)) = N3.frac (225790638464037876914179825636932887879823057442895) (1567381721976552351124899508070086689894288264341973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1567381721976552351124899508070086689894288264341973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1567381721976552351124899508070086689894288264341973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (225790638464037876914179825636932887879823057442895 : Int) * 1567381721976552351124899508070086689894288264341973 = (225790638464037876914179825636932887879823057442895 : Int) * 1567381721976552351124899508070086689894288264341973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082P03LogY ^ 2) * q11EdgeS004G029082P03LogH4)) = q11EdgeS004G029082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P03LogY ^ 2) 3 2 q11EdgeS004G029082P03LogH4 q11EdgeS004G029082P03LogH3 q11EdgeS004G029082P03LogH4_exact hBridge32
theorem q11EdgeS004G029082P03LogH2_exact : hsum (q11EdgeS004G029082P03LogY ^ 2) 2 4 = q11EdgeS004G029082P03LogH2 := by
  have hBridge1 : q11EdgeS004G029082P03LogY = N3.frac (126826937161) (1226338564937) := rfl
  have hInt2 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (126826937161 : Int) * (126826937161 : Int) * (1503906275851740565813969 : Int) = (16085071989640242739921 : Int) * 1226338564937 * 1226338564937 := rfl
  have hBridge6 : (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) = N3.frac (16085071989640242739921) (1503906275851740565813969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P03LogY ^ 2) = (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) := pow_two q11EdgeS004G029082P03LogY
  have hBridge8 : (q11EdgeS004G029082P03LogY ^ 2) = N3.frac (16085071989640242739921) (1503906275851740565813969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P03LogH2 = N3.frac (2375354501707249490719551584143760103604874788989883316702830687806887977312) (11785976041679225392227607140428745729953101159682966050053201802364582104185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P03LogH3 = N3.frac (225790638464037876914179825636932887879823057442895) (1567381721976552351124899508070086689894288264341973) := rfl
  have hInt19 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1567381721976552351124899508070086689894288264341973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2357195208335845078445521428085749145990620231936593210010640360472916420837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16085071989640242739921 : Int) * (225790638464037876914179825636932887879823057442895 : Int) * (2357195208335845078445521428085749145990620231936593210010640360472916420837 : Int) = (3631858674280882454806031211602191522850911410658021338438065466794311295 : Int) * 1503906275851740565813969 * 1567381721976552351124899508070086689894288264341973 := rfl
  have hBridge23 : ((q11EdgeS004G029082P03LogY ^ 2) * q11EdgeS004G029082P03LogH3) = N3.frac (3631858674280882454806031211602191522850911410658021338438065466794311295) (2357195208335845078445521428085749145990620231936593210010640360472916420837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2357195208335845078445521428085749145990620231936593210010640360472916420837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11785976041679225392227607140428745729953101159682966050053201802364582104185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2357195208335845078445521428085749145990620231936593210010640360472916420837 + (3631858674280882454806031211602191522850911410658021338438065466794311295 : Int) * 5) * (11785976041679225392227607140428745729953101159682966050053201802364582104185 : Int) = (2375354501707249490719551584143760103604874788989883316702830687806887977312 : Int) * 5 * 2357195208335845078445521428085749145990620231936593210010640360472916420837 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082P03LogY ^ 2) * q11EdgeS004G029082P03LogH3)) = N3.frac (2375354501707249490719551584143760103604874788989883316702830687806887977312) (11785976041679225392227607140428745729953101159682966050053201802364582104185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11785976041679225392227607140428745729953101159682966050053201802364582104185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11785976041679225392227607140428745729953101159682966050053201802364582104185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2375354501707249490719551584143760103604874788989883316702830687806887977312 : Int) * 11785976041679225392227607140428745729953101159682966050053201802364582104185 = (2375354501707249490719551584143760103604874788989883316702830687806887977312 : Int) * 11785976041679225392227607140428745729953101159682966050053201802364582104185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082P03LogY ^ 2) * q11EdgeS004G029082P03LogH3)) = q11EdgeS004G029082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P03LogY ^ 2) 2 3 q11EdgeS004G029082P03LogH3 q11EdgeS004G029082P03LogH2 q11EdgeS004G029082P03LogH3_exact hBridge32
theorem q11EdgeS004G029082P03LogH1_exact : hsum (q11EdgeS004G029082P03LogY ^ 2) 1 5 = q11EdgeS004G029082P03LogH1 := by
  have hBridge1 : q11EdgeS004G029082P03LogY = N3.frac (126826937161) (1226338564937) := rfl
  have hInt2 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (126826937161 : Int) * (126826937161 : Int) * (1503906275851740565813969 : Int) = (16085071989640242739921 : Int) * 1226338564937 * 1226338564937 := rfl
  have hBridge6 : (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) = N3.frac (16085071989640242739921) (1503906275851740565813969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P03LogY ^ 2) = (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) := pow_two q11EdgeS004G029082P03LogY
  have hBridge8 : (q11EdgeS004G029082P03LogY ^ 2) = N3.frac (16085071989640242739921) (1503906275851740565813969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P03LogH1 = N3.frac (5946542193534091303909257880304746063535951098511796500139848402889261898360855953689137646993459107) (17725003336119642506920180723733483021328851676516227191601694796611521440237307376151317295286360265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P03LogH2 = N3.frac (2375354501707249490719551584143760103604874788989883316702830687806887977312) (11785976041679225392227607140428745729953101159682966050053201802364582104185) := rfl
  have hInt19 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11785976041679225392227607140428745729953101159682966050053201802364582104185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17725003336119642506920180723733483021328851676516227191601694796611521440237307376151317295286360265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16085071989640242739921 : Int) * (2375354501707249490719551584143760103604874788989883316702830687806887977312 : Int) * (17725003336119642506920180723733483021328851676516227191601694796611521440237307376151317295286360265 : Int) = (38207748160877134935864305726918389759667206339720769605950137352088084948420161638698548564672352 : Int) * 1503906275851740565813969 * 11785976041679225392227607140428745729953101159682966050053201802364582104185 := rfl
  have hBridge23 : ((q11EdgeS004G029082P03LogY ^ 2) * q11EdgeS004G029082P03LogH2) = N3.frac (38207748160877134935864305726918389759667206339720769605950137352088084948420161638698548564672352) (17725003336119642506920180723733483021328851676516227191601694796611521440237307376151317295286360265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17725003336119642506920180723733483021328851676516227191601694796611521440237307376151317295286360265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17725003336119642506920180723733483021328851676516227191601694796611521440237307376151317295286360265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17725003336119642506920180723733483021328851676516227191601694796611521440237307376151317295286360265 + (38207748160877134935864305726918389759667206339720769605950137352088084948420161638698548564672352 : Int) * 3) * (17725003336119642506920180723733483021328851676516227191601694796611521440237307376151317295286360265 : Int) = (5946542193534091303909257880304746063535951098511796500139848402889261898360855953689137646993459107 : Int) * 3 * 17725003336119642506920180723733483021328851676516227191601694796611521440237307376151317295286360265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082P03LogY ^ 2) * q11EdgeS004G029082P03LogH2)) = N3.frac (5946542193534091303909257880304746063535951098511796500139848402889261898360855953689137646993459107) (17725003336119642506920180723733483021328851676516227191601694796611521440237307376151317295286360265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17725003336119642506920180723733483021328851676516227191601694796611521440237307376151317295286360265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17725003336119642506920180723733483021328851676516227191601694796611521440237307376151317295286360265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5946542193534091303909257880304746063535951098511796500139848402889261898360855953689137646993459107 : Int) * 17725003336119642506920180723733483021328851676516227191601694796611521440237307376151317295286360265 = (5946542193534091303909257880304746063535951098511796500139848402889261898360855953689137646993459107 : Int) * 17725003336119642506920180723733483021328851676516227191601694796611521440237307376151317295286360265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082P03LogY ^ 2) * q11EdgeS004G029082P03LogH2)) = q11EdgeS004G029082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P03LogY ^ 2) 1 4 q11EdgeS004G029082P03LogH2 q11EdgeS004G029082P03LogH1 q11EdgeS004G029082P03LogH2_exact hBridge32
theorem q11EdgeS004G029082P03LogH0_exact : hsum (q11EdgeS004G029082P03LogY ^ 2) 0 6 = q11EdgeS004G029082P03LogH0 := by
  have hBridge1 : q11EdgeS004G029082P03LogY = N3.frac (126826937161) (1226338564937) := rfl
  have hInt2 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (126826937161 : Int) * (126826937161 : Int) * (1503906275851740565813969 : Int) = (16085071989640242739921 : Int) * 1226338564937 * 1226338564937 := rfl
  have hBridge6 : (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) = N3.frac (16085071989640242739921) (1503906275851740565813969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P03LogY ^ 2) = (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) := pow_two q11EdgeS004G029082P03LogY
  have hBridge8 : (q11EdgeS004G029082P03LogY ^ 2) = N3.frac (16085071989640242739921) (1503906275851740565813969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P03LogH0 = N3.frac (26752394315955797946891146561691810203086581408969511105871834327889153511445569887063477777141281088807380248401224253452332) (26656743756683368887475023171497006974632597196378186831920568755384343543214221321018172843727496490684150791431593103541785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P03LogH1 = N3.frac (5946542193534091303909257880304746063535951098511796500139848402889261898360855953689137646993459107) (17725003336119642506920180723733483021328851676516227191601694796611521440237307376151317295286360265) := rfl
  have hInt19 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17725003336119642506920180723733483021328851676516227191601694796611521440237307376151317295286360265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26656743756683368887475023171497006974632597196378186831920568755384343543214221321018172843727496490684150791431593103541785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16085071989640242739921 : Int) * (5946542193534091303909257880304746063535951098511796500139848402889261898360855953689137646993459107 : Int) * (26656743756683368887475023171497006974632597196378186831920568755384343543214221321018172843727496490684150791431593103541785 : Int) = (95650559272429059416123390194803228453984212591324273951265572504809968231348566045304933413784598123229456969631149910547 : Int) * 1503906275851740565813969 * 17725003336119642506920180723733483021328851676516227191601694796611521440237307376151317295286360265 := rfl
  have hBridge23 : ((q11EdgeS004G029082P03LogY ^ 2) * q11EdgeS004G029082P03LogH1) = N3.frac (95650559272429059416123390194803228453984212591324273951265572504809968231348566045304933413784598123229456969631149910547) (26656743756683368887475023171497006974632597196378186831920568755384343543214221321018172843727496490684150791431593103541785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26656743756683368887475023171497006974632597196378186831920568755384343543214221321018172843727496490684150791431593103541785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26656743756683368887475023171497006974632597196378186831920568755384343543214221321018172843727496490684150791431593103541785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26656743756683368887475023171497006974632597196378186831920568755384343543214221321018172843727496490684150791431593103541785 + (95650559272429059416123390194803228453984212591324273951265572504809968231348566045304933413784598123229456969631149910547 : Int) * 1) * (26656743756683368887475023171497006974632597196378186831920568755384343543214221321018172843727496490684150791431593103541785 : Int) = (26752394315955797946891146561691810203086581408969511105871834327889153511445569887063477777141281088807380248401224253452332 : Int) * 1 * 26656743756683368887475023171497006974632597196378186831920568755384343543214221321018172843727496490684150791431593103541785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082P03LogY ^ 2) * q11EdgeS004G029082P03LogH1)) = N3.frac (26752394315955797946891146561691810203086581408969511105871834327889153511445569887063477777141281088807380248401224253452332) (26656743756683368887475023171497006974632597196378186831920568755384343543214221321018172843727496490684150791431593103541785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26656743756683368887475023171497006974632597196378186831920568755384343543214221321018172843727496490684150791431593103541785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26656743756683368887475023171497006974632597196378186831920568755384343543214221321018172843727496490684150791431593103541785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26752394315955797946891146561691810203086581408969511105871834327889153511445569887063477777141281088807380248401224253452332 : Int) * 26656743756683368887475023171497006974632597196378186831920568755384343543214221321018172843727496490684150791431593103541785 = (26752394315955797946891146561691810203086581408969511105871834327889153511445569887063477777141281088807380248401224253452332 : Int) * 26656743756683368887475023171497006974632597196378186831920568755384343543214221321018172843727496490684150791431593103541785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082P03LogY ^ 2) * q11EdgeS004G029082P03LogH1)) = q11EdgeS004G029082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P03LogY ^ 2) 0 5 q11EdgeS004G029082P03LogH1 q11EdgeS004G029082P03LogH0 q11EdgeS004G029082P03LogH1_exact hBridge32
theorem q11EdgeS004G029082P03LogP0_exact : (q11EdgeS004G029082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G029082P03LogP0 := by
  have hBridge1 : q11EdgeS004G029082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G029082P03LogP1_exact : (q11EdgeS004G029082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G029082P03LogP1 := by
  have hBridge1 : q11EdgeS004G029082P03LogP1 = N3.frac (16085071989640242739921) (1503906275851740565813969) := rfl
  have hBridge2 : q11EdgeS004G029082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082P03LogY = N3.frac (126826937161) (1226338564937) := rfl
  have hInt4 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (126826937161 : Int) * (126826937161 : Int) * (1503906275851740565813969 : Int) = (16085071989640242739921 : Int) * 1226338564937 * 1226338564937 := rfl
  have hBridge8 : (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) = N3.frac (16085071989640242739921) (1503906275851740565813969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P03LogY ^ 2) = (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) := pow_two q11EdgeS004G029082P03LogY
  have hBridge10 : (q11EdgeS004G029082P03LogY ^ 2) = N3.frac (16085071989640242739921) (1503906275851740565813969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (16085071989640242739921 : Int) * (1503906275851740565813969 : Int) = (16085071989640242739921 : Int) * 1 * 1503906275851740565813969 := rfl
  have hBridge15 : (q11EdgeS004G029082P03LogP0 * (q11EdgeS004G029082P03LogY ^ 2)) = N3.frac (16085071989640242739921) (1503906275851740565813969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16085071989640242739921 : Int) * 1503906275851740565813969 = (16085071989640242739921 : Int) * 1503906275851740565813969 := rfl
  have hBridge19 : (q11EdgeS004G029082P03LogP0 * (q11EdgeS004G029082P03LogY ^ 2)) = q11EdgeS004G029082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P03LogY ^ 2) 0 q11EdgeS004G029082P03LogP0 q11EdgeS004G029082P03LogP1 q11EdgeS004G029082P03LogP0_exact hBridge19
theorem q11EdgeS004G029082P03LogP2_exact : (q11EdgeS004G029082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G029082P03LogP2 := by
  have hBridge1 : q11EdgeS004G029082P03LogP2 = N3.frac (258729540911909117245537689111759549247086241) (2261734086546251588924818914964050057567515532961) := rfl
  have hBridge2 : q11EdgeS004G029082P03LogP1 = N3.frac (16085071989640242739921) (1503906275851740565813969) := rfl
  have hBridge3 : q11EdgeS004G029082P03LogY = N3.frac (126826937161) (1226338564937) := rfl
  have hInt4 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (126826937161 : Int) * (126826937161 : Int) * (1503906275851740565813969 : Int) = (16085071989640242739921 : Int) * 1226338564937 * 1226338564937 := rfl
  have hBridge8 : (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) = N3.frac (16085071989640242739921) (1503906275851740565813969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P03LogY ^ 2) = (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) := pow_two q11EdgeS004G029082P03LogY
  have hBridge10 : (q11EdgeS004G029082P03LogY ^ 2) = N3.frac (16085071989640242739921) (1503906275851740565813969) := hBridge9.trans hBridge8
  have hInt11 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2261734086546251588924818914964050057567515532961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16085071989640242739921 : Int) * (16085071989640242739921 : Int) * (2261734086546251588924818914964050057567515532961 : Int) = (258729540911909117245537689111759549247086241 : Int) * 1503906275851740565813969 * 1503906275851740565813969 := rfl
  have hBridge15 : (q11EdgeS004G029082P03LogP1 * (q11EdgeS004G029082P03LogY ^ 2)) = N3.frac (258729540911909117245537689111759549247086241) (2261734086546251588924818914964050057567515532961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2261734086546251588924818914964050057567515532961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2261734086546251588924818914964050057567515532961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (258729540911909117245537689111759549247086241 : Int) * 2261734086546251588924818914964050057567515532961 = (258729540911909117245537689111759549247086241 : Int) * 2261734086546251588924818914964050057567515532961 := rfl
  have hBridge19 : (q11EdgeS004G029082P03LogP1 * (q11EdgeS004G029082P03LogY ^ 2)) = q11EdgeS004G029082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P03LogY ^ 2) 1 q11EdgeS004G029082P03LogP1 q11EdgeS004G029082P03LogP2 q11EdgeS004G029082P03LogP1_exact hBridge19
theorem q11EdgeS004G029082P03LogP3_exact : (q11EdgeS004G029082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G029082P03LogP3 := by
  have hBridge1 : q11EdgeS004G029082P03LogP3 = N3.frac (4161683291414628568491858276499577298685356557567693776563620526961) (3401436087064711512908400329128065145729610724295228297273651313813732209) := rfl
  have hBridge2 : q11EdgeS004G029082P03LogP2 = N3.frac (258729540911909117245537689111759549247086241) (2261734086546251588924818914964050057567515532961) := rfl
  have hBridge3 : q11EdgeS004G029082P03LogY = N3.frac (126826937161) (1226338564937) := rfl
  have hInt4 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (126826937161 : Int) * (126826937161 : Int) * (1503906275851740565813969 : Int) = (16085071989640242739921 : Int) * 1226338564937 * 1226338564937 := rfl
  have hBridge8 : (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) = N3.frac (16085071989640242739921) (1503906275851740565813969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P03LogY ^ 2) = (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) := pow_two q11EdgeS004G029082P03LogY
  have hBridge10 : (q11EdgeS004G029082P03LogY ^ 2) = N3.frac (16085071989640242739921) (1503906275851740565813969) := hBridge9.trans hBridge8
  have hInt11 : (2261734086546251588924818914964050057567515532961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3401436087064711512908400329128065145729610724295228297273651313813732209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (258729540911909117245537689111759549247086241 : Int) * (16085071989640242739921 : Int) * (3401436087064711512908400329128065145729610724295228297273651313813732209 : Int) = (4161683291414628568491858276499577298685356557567693776563620526961 : Int) * 2261734086546251588924818914964050057567515532961 * 1503906275851740565813969 := rfl
  have hBridge15 : (q11EdgeS004G029082P03LogP2 * (q11EdgeS004G029082P03LogY ^ 2)) = N3.frac (4161683291414628568491858276499577298685356557567693776563620526961) (3401436087064711512908400329128065145729610724295228297273651313813732209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3401436087064711512908400329128065145729610724295228297273651313813732209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3401436087064711512908400329128065145729610724295228297273651313813732209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4161683291414628568491858276499577298685356557567693776563620526961 : Int) * 3401436087064711512908400329128065145729610724295228297273651313813732209 = (4161683291414628568491858276499577298685356557567693776563620526961 : Int) * 3401436087064711512908400329128065145729610724295228297273651313813732209 := rfl
  have hBridge19 : (q11EdgeS004G029082P03LogP2 * (q11EdgeS004G029082P03LogY ^ 2)) = q11EdgeS004G029082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P03LogY ^ 2) 2 q11EdgeS004G029082P03LogP2 q11EdgeS004G029082P03LogP3 q11EdgeS004G029082P03LogP2_exact hBridge19
theorem q11EdgeS004G029082P03LogP4_exact : (q11EdgeS004G029082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G029082P03LogP4 := by
  have hBridge1 : q11EdgeS004G029082P03LogP4 = N3.frac (66940975340487253685066304828632917131151025463318221610431082045585992777582228491510081) (5115441078245207072704236861106344306299812893655476822973072091374176461828948737706007877427521) := rfl
  have hBridge2 : q11EdgeS004G029082P03LogP3 = N3.frac (4161683291414628568491858276499577298685356557567693776563620526961) (3401436087064711512908400329128065145729610724295228297273651313813732209) := rfl
  have hBridge3 : q11EdgeS004G029082P03LogY = N3.frac (126826937161) (1226338564937) := rfl
  have hInt4 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (126826937161 : Int) * (126826937161 : Int) * (1503906275851740565813969 : Int) = (16085071989640242739921 : Int) * 1226338564937 * 1226338564937 := rfl
  have hBridge8 : (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) = N3.frac (16085071989640242739921) (1503906275851740565813969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P03LogY ^ 2) = (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) := pow_two q11EdgeS004G029082P03LogY
  have hBridge10 : (q11EdgeS004G029082P03LogY ^ 2) = N3.frac (16085071989640242739921) (1503906275851740565813969) := hBridge9.trans hBridge8
  have hInt11 : (3401436087064711512908400329128065145729610724295228297273651313813732209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5115441078245207072704236861106344306299812893655476822973072091374176461828948737706007877427521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4161683291414628568491858276499577298685356557567693776563620526961 : Int) * (16085071989640242739921 : Int) * (5115441078245207072704236861106344306299812893655476822973072091374176461828948737706007877427521 : Int) = (66940975340487253685066304828632917131151025463318221610431082045585992777582228491510081 : Int) * 3401436087064711512908400329128065145729610724295228297273651313813732209 * 1503906275851740565813969 := rfl
  have hBridge15 : (q11EdgeS004G029082P03LogP3 * (q11EdgeS004G029082P03LogY ^ 2)) = N3.frac (66940975340487253685066304828632917131151025463318221610431082045585992777582228491510081) (5115441078245207072704236861106344306299812893655476822973072091374176461828948737706007877427521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5115441078245207072704236861106344306299812893655476822973072091374176461828948737706007877427521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5115441078245207072704236861106344306299812893655476822973072091374176461828948737706007877427521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66940975340487253685066304828632917131151025463318221610431082045585992777582228491510081 : Int) * 5115441078245207072704236861106344306299812893655476822973072091374176461828948737706007877427521 = (66940975340487253685066304828632917131151025463318221610431082045585992777582228491510081 : Int) * 5115441078245207072704236861106344306299812893655476822973072091374176461828948737706007877427521 := rfl
  have hBridge19 : (q11EdgeS004G029082P03LogP3 * (q11EdgeS004G029082P03LogY ^ 2)) = q11EdgeS004G029082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P03LogY ^ 2) 3 q11EdgeS004G029082P03LogP3 q11EdgeS004G029082P03LogP4 q11EdgeS004G029082P03LogP3_exact hBridge19
theorem q11EdgeS004G029082P03LogP5_exact : (q11EdgeS004G029082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G029082P03LogP5 := by
  have hBridge1 : q11EdgeS004G029082P03LogP5 = N3.frac (1076750407408469735326174702589282235553674530245424744862323164710603542560250936092924691319502593946232643601) (7693143941322761583686875374169410382289349840224584944277220420024341570913195186441031123730879218090664009071166840849) := rfl
  have hBridge2 : q11EdgeS004G029082P03LogP4 = N3.frac (66940975340487253685066304828632917131151025463318221610431082045585992777582228491510081) (5115441078245207072704236861106344306299812893655476822973072091374176461828948737706007877427521) := rfl
  have hBridge3 : q11EdgeS004G029082P03LogY = N3.frac (126826937161) (1226338564937) := rfl
  have hInt4 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (126826937161 : Int) * (126826937161 : Int) * (1503906275851740565813969 : Int) = (16085071989640242739921 : Int) * 1226338564937 * 1226338564937 := rfl
  have hBridge8 : (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) = N3.frac (16085071989640242739921) (1503906275851740565813969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P03LogY ^ 2) = (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) := pow_two q11EdgeS004G029082P03LogY
  have hBridge10 : (q11EdgeS004G029082P03LogY ^ 2) = N3.frac (16085071989640242739921) (1503906275851740565813969) := hBridge9.trans hBridge8
  have hInt11 : (5115441078245207072704236861106344306299812893655476822973072091374176461828948737706007877427521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7693143941322761583686875374169410382289349840224584944277220420024341570913195186441031123730879218090664009071166840849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66940975340487253685066304828632917131151025463318221610431082045585992777582228491510081 : Int) * (16085071989640242739921 : Int) * (7693143941322761583686875374169410382289349840224584944277220420024341570913195186441031123730879218090664009071166840849 : Int) = (1076750407408469735326174702589282235553674530245424744862323164710603542560250936092924691319502593946232643601 : Int) * 5115441078245207072704236861106344306299812893655476822973072091374176461828948737706007877427521 * 1503906275851740565813969 := rfl
  have hBridge15 : (q11EdgeS004G029082P03LogP4 * (q11EdgeS004G029082P03LogY ^ 2)) = N3.frac (1076750407408469735326174702589282235553674530245424744862323164710603542560250936092924691319502593946232643601) (7693143941322761583686875374169410382289349840224584944277220420024341570913195186441031123730879218090664009071166840849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7693143941322761583686875374169410382289349840224584944277220420024341570913195186441031123730879218090664009071166840849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7693143941322761583686875374169410382289349840224584944277220420024341570913195186441031123730879218090664009071166840849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1076750407408469735326174702589282235553674530245424744862323164710603542560250936092924691319502593946232643601 : Int) * 7693143941322761583686875374169410382289349840224584944277220420024341570913195186441031123730879218090664009071166840849 = (1076750407408469735326174702589282235553674530245424744862323164710603542560250936092924691319502593946232643601 : Int) * 7693143941322761583686875374169410382289349840224584944277220420024341570913195186441031123730879218090664009071166840849 := rfl
  have hBridge19 : (q11EdgeS004G029082P03LogP4 * (q11EdgeS004G029082P03LogY ^ 2)) = q11EdgeS004G029082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P03LogY ^ 2) 4 q11EdgeS004G029082P03LogP4 q11EdgeS004G029082P03LogP5 q11EdgeS004G029082P03LogP4_exact hBridge19
theorem q11EdgeS004G029082P03LogP6_exact : (q11EdgeS004G029082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G029082P03LogP6 := by
  have hBridge1 : q11EdgeS004G029082P03LogP6 = N3.frac (17319607818039696252099548167506305234933389444093071560696229321377428484615726266089676047979241798330099173234867887883795327895521) (11569767454386095719506185989780650124766764356549298332826264636659681360929166552617847342638377428574986758074185144106217890508640941964019681) := rfl
  have hBridge2 : q11EdgeS004G029082P03LogP5 = N3.frac (1076750407408469735326174702589282235553674530245424744862323164710603542560250936092924691319502593946232643601) (7693143941322761583686875374169410382289349840224584944277220420024341570913195186441031123730879218090664009071166840849) := rfl
  have hBridge3 : q11EdgeS004G029082P03LogY = N3.frac (126826937161) (1226338564937) := rfl
  have hInt4 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (126826937161 : Int) * (126826937161 : Int) * (1503906275851740565813969 : Int) = (16085071989640242739921 : Int) * 1226338564937 * 1226338564937 := rfl
  have hBridge8 : (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) = N3.frac (16085071989640242739921) (1503906275851740565813969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P03LogY ^ 2) = (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) := pow_two q11EdgeS004G029082P03LogY
  have hBridge10 : (q11EdgeS004G029082P03LogY ^ 2) = N3.frac (16085071989640242739921) (1503906275851740565813969) := hBridge9.trans hBridge8
  have hInt11 : (7693143941322761583686875374169410382289349840224584944277220420024341570913195186441031123730879218090664009071166840849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11569767454386095719506185989780650124766764356549298332826264636659681360929166552617847342638377428574986758074185144106217890508640941964019681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1076750407408469735326174702589282235553674530245424744862323164710603542560250936092924691319502593946232643601 : Int) * (16085071989640242739921 : Int) * (11569767454386095719506185989780650124766764356549298332826264636659681360929166552617847342638377428574986758074185144106217890508640941964019681 : Int) = (17319607818039696252099548167506305234933389444093071560696229321377428484615726266089676047979241798330099173234867887883795327895521 : Int) * 7693143941322761583686875374169410382289349840224584944277220420024341570913195186441031123730879218090664009071166840849 * 1503906275851740565813969 := rfl
  have hBridge15 : (q11EdgeS004G029082P03LogP5 * (q11EdgeS004G029082P03LogY ^ 2)) = N3.frac (17319607818039696252099548167506305234933389444093071560696229321377428484615726266089676047979241798330099173234867887883795327895521) (11569767454386095719506185989780650124766764356549298332826264636659681360929166552617847342638377428574986758074185144106217890508640941964019681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11569767454386095719506185989780650124766764356549298332826264636659681360929166552617847342638377428574986758074185144106217890508640941964019681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11569767454386095719506185989780650124766764356549298332826264636659681360929166552617847342638377428574986758074185144106217890508640941964019681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17319607818039696252099548167506305234933389444093071560696229321377428484615726266089676047979241798330099173234867887883795327895521 : Int) * 11569767454386095719506185989780650124766764356549298332826264636659681360929166552617847342638377428574986758074185144106217890508640941964019681 = (17319607818039696252099548167506305234933389444093071560696229321377428484615726266089676047979241798330099173234867887883795327895521 : Int) * 11569767454386095719506185989780650124766764356549298332826264636659681360929166552617847342638377428574986758074185144106217890508640941964019681 := rfl
  have hBridge19 : (q11EdgeS004G029082P03LogP5 * (q11EdgeS004G029082P03LogY ^ 2)) = q11EdgeS004G029082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P03LogY ^ 2) 5 q11EdgeS004G029082P03LogP5 q11EdgeS004G029082P03LogP6 q11EdgeS004G029082P03LogP5_exact hBridge19
def q11EdgeS004G029082P03LogPositive : QI := ⟨((61897538845 : Rat) / 68719476736), ((990360621523 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G029082P03LogPositive_exact : logPos q11EdgeS004G029082P03LogArgument q11EdgeS004G029082P03LogK = q11EdgeS004G029082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G029082P03LogArgument q11EdgeS004G029082P03LogK q11EdgeS004G029082P03LogDown q11EdgeS004G029082P03LogUp q11EdgeS004G029082P03LogY q11EdgeS004G029082P03LogH0 q11EdgeS004G029082P03LogP6 q11EdgeS004G029082P03LogPositive
    q11EdgeS004G029082P03LogDown_exact q11EdgeS004G029082P03LogUp_exact q11EdgeS004G029082P03LogY_exact q11EdgeS004G029082P03LogH0_exact q11EdgeS004G029082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P03LogDown = N3.frac (676582751049) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G029082P03LogUp = N3.frac (1353165502099) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G029082P03LogY = N3.frac (126826937161) (1226338564937) := rfl
  have hBridge7 : q11EdgeS004G029082P03LogH0 = N3.frac (26752394315955797946891146561691810203086581408969511105871834327889153511445569887063477777141281088807380248401224253452332) (26656743756683368887475023171497006974632597196378186831920568755384343543214221321018172843727496490684150791431593103541785) := rfl
  have hBridge8 : q11EdgeS004G029082P03LogP6 = N3.frac (17319607818039696252099548167506305234933389444093071560696229321377428484615726266089676047979241798330099173234867887883795327895521) (11569767454386095719506185989780650124766764356549298332826264636659681360929166552617847342638377428574986758074185144106217890508640941964019681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (676582751049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 676582751048 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G029082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1226338564937 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1226338564936 rfl
  have hInt15 : (0 : Int) * 1226338564937 ≤ (126826937161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126826937161 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G029082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26656743756683368887475023171497006974632597196378186831920568755384343543214221321018172843727496490684150791431593103541785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (32690192884464416904160714149564461975261619208627595213387540711050876052663130019187334480874602408273305070894732682401138668915392545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126826937161 : Int) * (26752394315955797946891146561691810203086581408969511105871834327889153511445569887063477777141281088807380248401224253452332 : Int) * (32690192884464416904160714149564461975261619208627595213387540711050876052663130019187334480874602408273305070894732682401138668915392545 : Int) = (3392924232816019565863976260286928422475200508597687026789298750423000342169589786338433562859617218869211275197014639108068047872909452 : Int) * 1226338564937 * 26656743756683368887475023171497006974632597196378186831920568755384343543214221321018172843727496490684150791431593103541785 := rfl
  have hBridge21 : (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogH0) = N3.frac (3392924232816019565863976260286928422475200508597687026789298750423000342169589786338433562859617218869211275197014639108068047872909452) (32690192884464416904160714149564461975261619208627595213387540711050876052663130019187334480874602408273305070894732682401138668915392545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (32690192884464416904160714149564461975261619208627595213387540711050876052663130019187334480874602408273305070894732682401138668915392545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32690192884464416904160714149564461975261619208627595213387540711050876052663130019187334480874602408273305070894732682401138668915392545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3392924232816019565863976260286928422475200508597687026789298750423000342169589786338433562859617218869211275197014639108068047872909452 : Int) * (32690192884464416904160714149564461975261619208627595213387540711050876052663130019187334480874602408273305070894732682401138668915392545 : Int) = (6785848465632039131727952520573856844950401017195374053578597500846000684339179572676867125719234437738422550394029278216136095745818904 : Int) * 1 * 32690192884464416904160714149564461975261619208627595213387540711050876052663130019187334480874602408273305070894732682401138668915392545 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogH0)) = N3.frac (6785848465632039131727952520573856844950401017195374053578597500846000684339179572676867125719234437738422550394029278216136095745818904) (32690192884464416904160714149564461975261619208627595213387540711050876052663130019187334480874602408273305070894732682401138668915392545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (11569767454386095719506185989780650124766764356549298332826264636659681360929166552617847342638377428574986758074185144106217890508640941964019681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14188452016666652230985534605001817421417363802843508714772447973863425361409561251044830410745286707100821477790474207408863791345002125766359797885564525097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126826937161 : Int) * (17319607818039696252099548167506305234933389444093071560696229321377428484615726266089676047979241798330099173234867887883795327895521 : Int) * (14188452016666652230985534605001817421417363802843508714772447973863425361409561251044830410745286707100821477790474207408863791345002125766359797885564525097 : Int) = (2196592812391684878768556609756814876102182325046732709463896873551980796382130170381732509327910120589236122578756642710774903321190632240355881 : Int) * 1226338564937 * 11569767454386095719506185989780650124766764356549298332826264636659681360929166552617847342638377428574986758074185144106217890508640941964019681 := rfl
  have hBridge31 : (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogP6) = N3.frac (2196592812391684878768556609756814876102182325046732709463896873551980796382130170381732509327910120589236122578756642710774903321190632240355881) (14188452016666652230985534605001817421417363802843508714772447973863425361409561251044830410745286707100821477790474207408863791345002125766359797885564525097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1226338564937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (126826937161 : Int) * (126826937161 : Int) * (1503906275851740565813969 : Int) = (16085071989640242739921 : Int) * 1226338564937 * 1226338564937 := rfl
  have hBridge36 : (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) = N3.frac (16085071989640242739921) (1503906275851740565813969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G029082P03LogY ^ 2) = (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogY) := pow_two q11EdgeS004G029082P03LogY
  have hBridge38 : (q11EdgeS004G029082P03LogY ^ 2) = N3.frac (16085071989640242739921) (1503906275851740565813969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1503906275851740565813969 - (16085071989640242739921 : Int) * 1) * (1503906275851740565813969 : Int) = (1487821203862100323074048 : Int) * 1 * 1503906275851740565813969 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G029082P03LogY ^ 2)) = N3.frac (1487821203862100323074048) (1503906275851740565813969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (14188452016666652230985534605001817421417363802843508714772447973863425361409561251044830410745286707100821477790474207408863791345002125766359797885564525097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1503906275851740565813969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14036699027950393828597878305667114746681380684054668369115243614794314211951134195641690545275101919871775384032726752934253304860551015649443325792825114624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1487821203862100323074048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2196592812391684878768556609756814876102182325046732709463896873551980796382130170381732509327910120589236122578756642710774903321190632240355881 : Int) * 1503906275851740565813969 * (14036699027950393828597878305667114746681380684054668369115243614794314211951134195641690545275101919871775384032726752934253304860551015649443325792825114624 : Int) = (2196592812391684878768556609756814876102182325046732709463896873551980796382130170381732509327910120589236122578756642710774903321190632240355881 : Int) * 14188452016666652230985534605001817421417363802843508714772447973863425361409561251044830410745286707100821477790474207408863791345002125766359797885564525097 * (1487821203862100323074048 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogP6) / ((1 : Rat) - (q11EdgeS004G029082P03LogY ^ 2))) = N3.frac (2196592812391684878768556609756814876102182325046732709463896873551980796382130170381732509327910120589236122578756642710774903321190632240355881) (14036699027950393828597878305667114746681380684054668369115243614794314211951134195641690545275101919871775384032726752934253304860551015649443325792825114624) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14036699027950393828597878305667114746681380684054668369115243614794314211951134195641690545275101919871775384032726752934253304860551015649443325792825114624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7018349513975196914298939152833557373340690342027334184557621807397157105975567097820845272637550959935887692016363376467126652430275507824721662896412557312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2196592812391684878768556609756814876102182325046732709463896873551980796382130170381732509327910120589236122578756642710774903321190632240355881 : Int) * (7018349513975196914298939152833557373340690342027334184557621807397157105975567097820845272637550959935887692016363376467126652430275507824721662896412557312 : Int) = (2196592812391684878768556609756814876102182325046732709463896873551980796382130170381732509327910120589236122578756642710774903321190632240355881 : Int) * 1 * 14036699027950393828597878305667114746681380684054668369115243614794314211951134195641690545275101919871775384032726752934253304860551015649443325792825114624 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogP6) / ((1 : Rat) - (q11EdgeS004G029082P03LogY ^ 2)))) = N3.frac (2196592812391684878768556609756814876102182325046732709463896873551980796382130170381732509327910120589236122578756642710774903321190632240355881) (7018349513975196914298939152833557373340690342027334184557621807397157105975567097820845272637550959935887692016363376467126652430275507824721662896412557312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G029082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G029082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G029082P03LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G029082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1353165502099 : Int) * 549755813888 - (676582751049 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G029082P03LogUp - q11EdgeS004G029082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1353165502098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (676582751049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1353165502098 : Int) = (1 : Int) * 1099511627776 * (676582751049 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G029082P03LogUp - q11EdgeS004G029082P03LogDown) / q11EdgeS004G029082P03LogDown) = N3.frac (1) (1353165502098) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (32690192884464416904160714149564461975261619208627595213387540711050876052663130019187334480874602408273305070894732682401138668915392545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (7018349513975196914298939152833557373340690342027334184557621807397157105975567097820845272637550959935887692016363376467126652430275507824721662896412557312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8106193688641352436015274721522758766208497345041570983164053187543716457401779997983076289896371358725950284278899699819531283556968211537553520645356503695360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6785848465632039131727952520573856844950401017195374053578597500846000684339179572676867125719234437738422550394029278216136095745818904 : Int) * 7018349513975196914298939152833557373340690342027334184557621807397157105975567097820845272637550959935887692016363376467126652430275507824721662896412557312 - (2196592812391684878768556609756814876102182325046732709463896873551980796382130170381732509327910120589236122578756642710774903321190632240355881 : Int) * 32690192884464416904160714149564461975261619208627595213387540711050876052663130019187334480874602408273305070894732682401138668915392545) * (8106193688641352436015274721522758766208497345041570983164053187543716457401779997983076289896371358725950284278899699819531283556968211537553520645356503695360 : Int) = (1682688205557870730445599542245273415639975491545935262412711558550352786644057355983977770835279151302262715687694116709018941247241110972863918262377787324677 : Int) * 32690192884464416904160714149564461975261619208627595213387540711050876052663130019187334480874602408273305070894732682401138668915392545 * 7018349513975196914298939152833557373340690342027334184557621807397157105975567097820845272637550959935887692016363376467126652430275507824721662896412557312 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogP6) / ((1 : Rat) - (q11EdgeS004G029082P03LogY ^ 2))))) = N3.frac (1682688205557870730445599542245273415639975491545935262412711558550352786644057355983977770835279151302262715687694116709018941247241110972863918262377787324677) (8106193688641352436015274721522758766208497345041570983164053187543716457401779997983076289896371358725950284278899699819531283556968211537553520645356503695360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G029082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (8106193688641352436015274721522758766208497345041570983164053187543716457401779997983076289896371358725950284278899699819531283556968211537553520645356503695360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (773066872467169993974235031273151280041551336769253824535756415132877012005022048757846478452336440918536213329210252744629982333847829011683799805198336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1682688205557870730445599542245273415639975491545935262412711558550352786644057355983977770835279151302262715687694116709018941247241110972863918262377787324677 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 8106193688641352436015274721522758766208497345041570983164053187543716457401779997983076289896371358725950284278899699819531283556968211537553520645356503695360) * (773066872467169993974235031273151280041551336769253824535756415132877012005022048757846478452336440918536213329210252744629982333847829011683799805198336000000000000000000000 : Int) = (696322775450939878085721235324857583879374922280412042805350110794244350012083313991575964904690431586405143678965636442154041529301629999254258609066671694635124976231733237 : Int) * 8106193688641352436015274721522758766208497345041570983164053187543716457401779997983076289896371358725950284278899699819531283556968211537553520645356503695360 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogP6) / ((1 : Rat) - (q11EdgeS004G029082P03LogY ^ 2))))) + ((q11EdgeS004G029082P03LogK : Rat) * L2.lo)) = N3.frac (696322775450939878085721235324857583879374922280412042805350110794244350012083313991575964904690431586405143678965636442154041529301629999254258609066671694635124976231733237) (773066872467169993974235031273151280041551336769253824535756415132877012005022048757846478452336440918536213329210252744629982333847829011683799805198336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (32690192884464416904160714149564461975261619208627595213387540711050876052663130019187334480874602408273305070894732682401138668915392545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (7018349513975196914298939152833557373340690342027334184557621807397157105975567097820845272637550959935887692016363376467126652430275507824721662896412557312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8106193688641352436015274721522758766208497345041570983164053187543716457401779997983076289896371358725950284278899699819531283556968211537553520645356503695360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6785848465632039131727952520573856844950401017195374053578597500846000684339179572676867125719234437738422550394029278216136095745818904 : Int) * 7018349513975196914298939152833557373340690342027334184557621807397157105975567097820845272637550959935887692016363376467126652430275507824721662896412557312 + (2196592812391684878768556609756814876102182325046732709463896873551980796382130170381732509327910120589236122578756642710774903321190632240355881 : Int) * 32690192884464416904160714149564461975261619208627595213387540711050876052663130019187334480874602408273305070894732682401138668915392545) * (8106193688641352436015274721522758766208497345041570983164053187543716457401779997983076289896371358725950284278899699819531283556968211537553520645356503695360 : Int) = (1682688205562944859842224334315228781408513733909731303583569511109214388421962431623620491528860953398810188066255252152175869091903000999535868622853009409787 : Int) * 32690192884464416904160714149564461975261619208627595213387540711050876052663130019187334480874602408273305070894732682401138668915392545 * 7018349513975196914298939152833557373340690342027334184557621807397157105975567097820845272637550959935887692016363376467126652430275507824721662896412557312 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogP6) / ((1 : Rat) - (q11EdgeS004G029082P03LogY ^ 2))))) = N3.frac (1682688205562944859842224334315228781408513733909731303583569511109214388421962431623620491528860953398810188066255252152175869091903000999535868622853009409787) (8106193688641352436015274721522758766208497345041570983164053187543716457401779997983076289896371358725950284278899699819531283556968211537553520645356503695360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (8106193688641352436015274721522758766208497345041570983164053187543716457401779997983076289896371358725950284278899699819531283556968211537553520645356503695360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1353165502098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8106193688641352436015274721522758766208497345041570983164053187543716457401779997983076289896371358725950284278899699819531283556968211537553520645356503695360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1682688205562944859842224334315228781408513733909731303583569511109214388421962431623620491528860953398810188066255252152175869091903000999535868622853009409787 : Int) * 1353165502098 + (1 : Int) * 8106193688641352436015274721522758766208497345041570983164053187543716457401779997983076289896371358725950284278899699819531283556968211537553520645356503695360) * (8106193688641352436015274721522758766208497345041570983164053187543716457401779997983076289896371358725950284278899699819531283556968211537553520645356503695360 : Int) = (1682688205568935401040675814937269520975463443427708230113492110468558415247683267823656234126723586106768355738598150716840352860631544800545045487782170298107 : Int) * 8106193688641352436015274721522758766208497345041570983164053187543716457401779997983076289896371358725950284278899699819531283556968211537553520645356503695360 * 1353165502098 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogP6) / ((1 : Rat) - (q11EdgeS004G029082P03LogY ^ 2))))) + ((q11EdgeS004G029082P03LogUp - q11EdgeS004G029082P03LogDown) / q11EdgeS004G029082P03LogDown)) = N3.frac (1682688205568935401040675814937269520975463443427708230113492110468558415247683267823656234126723586106768355738598150716840352860631544800545045487782170298107) (8106193688641352436015274721522758766208497345041570983164053187543716457401779997983076289896371358725950284278899699819531283556968211537553520645356503695360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G029082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8106193688641352436015274721522758766208497345041570983164053187543716457401779997983076289896371358725950284278899699819531283556968211537553520645356503695360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (773066872467169993974235031273151280041551336769253824535756415132877012005022048757846478452336440918536213329210252744629982333847829011683799805198336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1682688205568935401040675814937269520975463443427708230113492110468558415247683267823656234126723586106768355738598150716840352860631544800545045487782170298107 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 8106193688641352436015274721522758766208497345041570983164053187543716457401779997983076289896371358725950284278899699819531283556968211537553520645356503695360) * (773066872467169993974235031273151280041551336769253824535756415132877012005022048757846478452336440918536213329210252744629982333847829011683799805198336000000000000000000000 : Int) = (696322775451995087303096272172986613894510041394648466914521887495527537838887471728089310599122329207797271320719825491545536461254042940948581052929715592737651976720525323 : Int) * 8106193688641352436015274721522758766208497345041570983164053187543716457401779997983076289896371358725950284278899699819531283556968211537553520645356503695360 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogP6) / ((1 : Rat) - (q11EdgeS004G029082P03LogY ^ 2))))) + ((q11EdgeS004G029082P03LogUp - q11EdgeS004G029082P03LogDown) / q11EdgeS004G029082P03LogDown)) + ((q11EdgeS004G029082P03LogK : Rat) * L2.hi)) = N3.frac (696322775451995087303096272172986613894510041394648466914521887495527537838887471728089310599122329207797271320719825491545536461254042940948581052929715592737651976720525323) (773066872467169993974235031273151280041551336769253824535756415132877012005022048757846478452336440918536213329210252744629982333847829011683799805198336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (773066872467169993974235031273151280041551336769253824535756415132877012005022048757846478452336440918536213329210252744629982333847829011683799805198336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (990360621520 : Int) * 773066872467169993974235031273151280041551336769253824535756415132877012005022048757846478452336440918536213329210252744629982333847829011683799805198336000000000000000000000 ≤ (696322775450939878085721235324857583879374922280412042805350110794244350012083313991575964904690431586405143678965636442154041529301629999254258609066671694635124976231733237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 455986755324285876768975615655624322144288611035141086638342498662672266681622747114819806714001597334689817552580319043383527856268232563478859249059949001746321999671590912 rfl
  have hInt114 : (696322775450939878085721235324857583879374922280412042805350110794244350012083313991575964904690431586405143678965636442154041529301629999254258609066671694635124976231733237 : Int) * 1099511627776 < ((990360621520 : Int)+1) * 773066872467169993974235031273151280041551336769253824535756415132877012005022048757846478452336440918536213329210252744629982333847829011683799805198336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317080117142884117205259415617526957897262725734112737897413916470204745323399301643026671738334843583846395776629933701246454477579596448204940556138386998253678000328409087 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogP6) / ((1 : Rat) - (q11EdgeS004G029082P03LogY ^ 2))))) + ((q11EdgeS004G029082P03LogK : Rat) * L2.lo))) = N3.frac (990360621520) 1099511627776 := root129_rdn_cert (990360621520 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (773066872467169993974235031273151280041551336769253824535756415132877012005022048757846478452336440918536213329210252744629982333847829011683799805198336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((990360621523 : Int)-1) * 773066872467169993974235031273151280041551336769253824535756415132877012005022048757846478452336440918536213329210252744629982333847829011683799805198336000000000000000000000 < (696322775451995087303096272172986613894510041394648466914521887495527537838887471728089310599122329207797271320719825491545536461254042940948581052929715592737651976720525323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70067814630211675574835845130498495938927905081584369592699223788705679510031084831743703082769538074729976657436468475175470481825624209377037651517017048168856121558171647 rfl
  have hInt118 : (696322775451995087303096272172986613894510041394648466914521887495527537838887471728089310599122329207797271320719825491545536461254042940948581052929715592737651976720525323 : Int) * 1099511627776 ≤ (990360621523 : Int) * 773066872467169993974235031273151280041551336769253824535756415132877012005022048757846478452336440918536213329210252744629982333847829011683799805198336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 702999057836958318399399186142652784102623431687669454943057191344171332494990963926102775369566902843806236671773784269454511852022204802306762153681318951831143878441828352 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogP6) / ((1 : Rat) - (q11EdgeS004G029082P03LogY ^ 2))))) + ((q11EdgeS004G029082P03LogUp - q11EdgeS004G029082P03LogDown) / q11EdgeS004G029082P03LogDown)) + ((q11EdgeS004G029082P03LogK : Rat) * L2.hi))) = N3.frac (990360621523) 1099511627776 := root129_rup_cert (990360621523 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G029082P03LogPositive.lo = N3.frac (61897538845) (68719476736) := rfl
  have hBridge121 : q11EdgeS004G029082P03LogPositive.hi = N3.frac (990360621523) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (990360621520 : Int) * 68719476736 = (61897538845 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogP6) / ((1 : Rat) - (q11EdgeS004G029082P03LogY ^ 2))))) + ((q11EdgeS004G029082P03LogK : Rat) * L2.lo))) = q11EdgeS004G029082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (990360621523 : Int) * 1099511627776 = (990360621523 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082P03LogY * q11EdgeS004G029082P03LogP6) / ((1 : Rat) - (q11EdgeS004G029082P03LogY ^ 2))))) + ((q11EdgeS004G029082P03LogUp - q11EdgeS004G029082P03LogDown) / q11EdgeS004G029082P03LogDown)) + ((q11EdgeS004G029082P03LogK : Rat) * L2.hi))) = q11EdgeS004G029082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G029082P03LogValue : QI := ⟨((61897538845 : Rat) / 68719476736), ((990360621523 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G029082P03LogValue_exact : logI q11EdgeS004G029082P03LogArgument = q11EdgeS004G029082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G029082P03LogArgument q11EdgeS004G029082P03LogK q11EdgeS004G029082P03LogPositive q11EdgeS004G029082P03LogValue q11EdgeS004G029082P03LogK_exact q11EdgeS004G029082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P03LogArgument = N3.frac (23312805760545415905493424890851664025601) (9471384309626193502839970882462876562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9471384309626193502839970882462876562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9471384309626193502839970882462876562499 rfl
  have hInt7 : (0 : Int) * 9471384309626193502839970882462876562500 < (23312805760545415905493424890851664025601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23312805760545415905493424890851664025600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G029082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082P03LogPositive.lo = N3.frac (61897538845) (68719476736) := rfl
  have hBridge10 : q11EdgeS004G029082P03LogPositive.hi = N3.frac (990360621523) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G029082P03LogValue.lo = N3.frac (61897538845) (68719476736) := rfl
  have hBridge12 : q11EdgeS004G029082P03LogValue.hi = N3.frac (990360621523) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (61897538845 : Int) * 68719476736 = (61897538845 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS004G029082P03LogPositive.lo = q11EdgeS004G029082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (990360621523 : Int) * 1099511627776 = (990360621523 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G029082P03LogPositive.hi = q11EdgeS004G029082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G029082P03AtanMagnitude : Rat := ((41430368950424635733 : Rat) / 29560721909375000000)
def q11EdgeS004G029082P03AtanReduced : Rat := ((29560721909375000000 : Rat) / 41430368950424635733)
def q11EdgeS004G029082P03AtanRatio : Rat := ((-6048219213773907199 : Rat) / 254403641529823542932)
def q11EdgeS004G029082P03AtanDown : Rat := ((-102109009 : Rat) / 4294967296)
def q11EdgeS004G029082P03AtanUp : Rat := ((-26139906303 : Rat) / 1099511627776)
def q11EdgeS004G029082P03AtanIndex : Nat := 3
theorem q11EdgeS004G029082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G029082P03AtanArgument = q11EdgeS004G029082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G029082P03AtanArgument = N3.frac (41430368950424635733) (29560721909375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29560721909375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29560721909374999999 rfl
  have hInt5 : (0 : Int) * 29560721909375000000 ≤ (41430368950424635733 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41430368950424635733 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G029082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G029082P03AtanMagnitude = N3.frac (41430368950424635733) (29560721909375000000) := rfl
  have hInt8 : (29560721909375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29560721909375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (41430368950424635733 : Int) * 29560721909375000000 = (41430368950424635733 : Int) * 29560721909375000000 := rfl
  have hBridge11 : q11EdgeS004G029082P03AtanArgument = q11EdgeS004G029082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G029082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G029082P03AtanMagnitude = q11EdgeS004G029082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G029082P03AtanMagnitude = N3.frac (41430368950424635733) (29560721909375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29560721909375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29560721909374999999 rfl
  have hInt5 : (1 : Int) * 29560721909375000000 < (41430368950424635733 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11869647041049635732 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G029082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29560721909375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41430368950424635733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (41430368950424635733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29560721909375000000 * (41430368950424635733 : Int) = (29560721909375000000 : Int) * 1 * (41430368950424635733 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G029082P03AtanMagnitude) = N3.frac (29560721909375000000) (41430368950424635733) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G029082P03AtanReduced = N3.frac (29560721909375000000) (41430368950424635733) := rfl
  have hInt14 : (41430368950424635733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (41430368950424635733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29560721909375000000 : Int) * 41430368950424635733 = (29560721909375000000 : Int) * 41430368950424635733 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G029082P03AtanMagnitude) = q11EdgeS004G029082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G029082P03AtanIndex_exact : atIdx q11EdgeS004G029082P03AtanReduced = q11EdgeS004G029082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G029082P03AtanReduced = N3.frac (29560721909375000000) (41430368950424635733) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (41430368950424635733 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41430368950424635732 rfl
  have hInt12 : (1 : Int) * 41430368950424635733 ≤ (29560721909375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195055406324575364267 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (41430368950424635733 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41430368950424635732 rfl
  have hInt24 : (3 : Int) * 41430368950424635733 ≤ (29560721909375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112194668423726092801 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (41430368950424635733 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41430368950424635732 rfl
  have hInt36 : (5 : Int) * 41430368950424635733 ≤ (29560721909375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29333930522876821335 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G029082P03AtanIndex]
theorem q11EdgeS004G029082P03AtanRatio_exact : (q11EdgeS004G029082P03AtanReduced - (q11EdgeS004G029082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G029082P03AtanReduced * ((q11EdgeS004G029082P03AtanIndex : Rat) / 4)) = q11EdgeS004G029082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G029082P03AtanReduced = N3.frac (29560721909375000000) (41430368950424635733) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G029082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G029082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G029082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G029082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (41430368950424635733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (165721475801698542932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29560721909375000000 : Int) * 4 - (3 : Int) * 41430368950424635733) * (165721475801698542932 : Int) = (-6048219213773907199 : Int) * 41430368950424635733 * 4 := rfl
  have hBridge16 : (q11EdgeS004G029082P03AtanReduced - ((q11EdgeS004G029082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-6048219213773907199) (165721475801698542932) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (41430368950424635733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41430368950424635733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29560721909375000000 : Int) * (3 : Int) * (41430368950424635733 : Int) = (22170541432031250000 : Int) * 41430368950424635733 * 4 := rfl
  have hBridge22 : (q11EdgeS004G029082P03AtanReduced * ((q11EdgeS004G029082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (22170541432031250000) (41430368950424635733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41430368950424635733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41430368950424635733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 41430368950424635733 + (22170541432031250000 : Int) * 1) * (41430368950424635733 : Int) = (63600910382455885733 : Int) * 1 * 41430368950424635733 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G029082P03AtanReduced * ((q11EdgeS004G029082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (63600910382455885733) (41430368950424635733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (165721475801698542932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (41430368950424635733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (254403641529823542932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63600910382455885733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-6048219213773907199 : Int) * 41430368950424635733 * (254403641529823542932 : Int) = (-6048219213773907199 : Int) * 165721475801698542932 * (63600910382455885733 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G029082P03AtanReduced - ((q11EdgeS004G029082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082P03AtanReduced * ((q11EdgeS004G029082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-6048219213773907199) (254403641529823542932) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G029082P03AtanRatio = N3.frac (-6048219213773907199) (254403641529823542932) := rfl
  have hInt35 : (254403641529823542932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (254403641529823542932 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-6048219213773907199 : Int) * 254403641529823542932 = (-6048219213773907199 : Int) * 254403641529823542932 := rfl
  have hBridge38 : ((q11EdgeS004G029082P03AtanReduced - ((q11EdgeS004G029082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082P03AtanReduced * ((q11EdgeS004G029082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G029082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G029082P03AtanDown_exact : rdn q11EdgeS004G029082P03AtanRatio = q11EdgeS004G029082P03AtanDown := by
  have hBridge1 : q11EdgeS004G029082P03AtanRatio = N3.frac (-6048219213773907199) (254403641529823542932) := rfl
  have hInt2 : 0 < (254403641529823542932 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-26139906304 : Int) * 254403641529823542932 ≤ (-6048219213773907199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103363009487746683904 rfl
  have hInt4 : (-6048219213773907199 : Int) * 1099511627776 < ((-26139906304 : Int)+1) * 254403641529823542932 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151040632042076859027 rfl
  have hBridge5 : (rdn q11EdgeS004G029082P03AtanRatio) = N3.frac (-26139906304) 1099511627776 := root129_rdn_cert (-26139906304 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082P03AtanDown = N3.frac (-102109009) (4294967296) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-26139906304 : Int) * 4294967296 = (-102109009 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G029082P03AtanRatio) = q11EdgeS004G029082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G029082P03AtanUp_exact : rup q11EdgeS004G029082P03AtanRatio = q11EdgeS004G029082P03AtanUp := by
  have hBridge1 : q11EdgeS004G029082P03AtanRatio = N3.frac (-6048219213773907199) (254403641529823542932) := rfl
  have hInt2 : 0 < (254403641529823542932 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-26139906303 : Int)-1) * 254403641529823542932 < (-6048219213773907199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103363009487746683903 rfl
  have hInt4 : (-6048219213773907199 : Int) * 1099511627776 ≤ (-26139906303 : Int) * 254403641529823542932 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151040632042076859028 rfl
  have hBridge5 : (rup q11EdgeS004G029082P03AtanRatio) = N3.frac (-26139906303) 1099511627776 := root129_rup_cert (-26139906303 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082P03AtanUp = N3.frac (-26139906303) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-26139906303 : Int) * 1099511627776 = (-26139906303 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G029082P03AtanRatio) = q11EdgeS004G029082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G029082P03AtanH0 : Rat := ((7399801146942885417095445335867135362621516638478841818775851989286637418234058937116124077813083493 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G029082P03AtanH1 : Rat := ((133694526856851697671174968515705446675353941979807652137543641708677466332467387 : Rat) / (3465 * 2 ^ 256))
def q11EdgeS004G029082P03AtanH2 : Rat := ((4348276079178851799968628030372797709044975073987924731356453 : Rat) / (3465 * 2 ^ 192))
def q11EdgeS004G029082P03AtanH3 : Rat := ((33673151735957450086035461143632698506495 : Rat) / (693 * 2 ^ 128))
def q11EdgeS004G029082P03AtanH4 : Rat := ((202820348563334409047 : Rat) / (99 * 2 ^ 64))
def q11EdgeS004G029082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082P03AtanP1 : Rat := ((10426249718962081 : Rat) / (1 * 2 ^ 64))
def q11EdgeS004G029082P03AtanP2 : Rat := ((108706683202156873034811915850561 : Rat) / (1 * 2 ^ 128))
def q11EdgeS004G029082P03AtanP3 : Rat := ((1133403025185788068952783828386156239205221577441 : Rat) / (1 * 2 ^ 192))
def q11EdgeS004G029082P03AtanP4 : Rat := ((11817142972814095267400495117192285102514963596692540192084014721 : Rat) / (1 * 2 ^ 256))
def q11EdgeS004G029082P03AtanP5 : Rat := ((123208483599237691176587504397642375244715711134508561602489180077674479644794401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G029082P03AtanP6 : Rat := ((1284602417500296143754504753093105057578455538224150686560537573337989154350643504645372360108481 : Rat) / (1 * 2 ^ 384))
theorem q11EdgeS004G029082P03AtanH6_exact : hsum (-q11EdgeS004G029082P03AtanDown ^ 2) 6 0 = q11EdgeS004G029082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G029082P03AtanDown = N3.frac (-102109009) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102109009 : Int) * (-102109009 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (10426249718962081 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P03AtanDown ^ 2) = (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) := pow_two q11EdgeS004G029082P03AtanDown
  have hBridge8 : (q11EdgeS004G029082P03AtanDown ^ 2) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P03AtanDown ^ 2)) = N3.frac (-10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G029082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G029082P03AtanH5_exact : hsum (-q11EdgeS004G029082P03AtanDown ^ 2) 5 1 = q11EdgeS004G029082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G029082P03AtanDown = N3.frac (-102109009) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102109009 : Int) * (-102109009 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (10426249718962081 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P03AtanDown ^ 2) = (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) := pow_two q11EdgeS004G029082P03AtanDown
  have hBridge8 : (q11EdgeS004G029082P03AtanDown ^ 2) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P03AtanDown ^ 2)) = N3.frac (-10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10426249718962081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P03AtanDown ^ 2)) * q11EdgeS004G029082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082P03AtanDown ^ 2)) * q11EdgeS004G029082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082P03AtanDown ^ 2)) * q11EdgeS004G029082P03AtanH6)) = q11EdgeS004G029082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P03AtanDown ^ 2) 5 0 q11EdgeS004G029082P03AtanH6 q11EdgeS004G029082P03AtanH5 q11EdgeS004G029082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d505d26177bc6a1e : q11EdgeS004G029082P03AtanH4 = N3.frac (202820348563334409047) (((99 * 2 ^ 64 : Nat) : Int)) := by simp only [q11EdgeS004G029082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P03AtanH4_exact : hsum (-q11EdgeS004G029082P03AtanDown ^ 2) 4 2 = q11EdgeS004G029082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G029082P03AtanDown = N3.frac (-102109009) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102109009 : Int) * (-102109009 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (10426249718962081 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P03AtanDown ^ 2) = (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) := pow_two q11EdgeS004G029082P03AtanDown
  have hBridge8 : (q11EdgeS004G029082P03AtanDown ^ 2) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P03AtanDown ^ 2)) = N3.frac (-10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P03AtanH4 = N3.frac (202820348563334409047) (((99 * 2 ^ 64 : Nat) : Int)) := root158SharedFracBridge_d505d26177bc6a1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10426249718962081 : Int) * (1 : Int) * (((11 * 2 ^ 64 : Nat) : Int) : Int) = (-10426249718962081 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P03AtanDown ^ 2)) * q11EdgeS004G029082P03AtanH5) = N3.frac (-10426249718962081) (((11 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 64 : Nat) : Int) + (-10426249718962081 : Int) * 9) * (((99 * 2 ^ 64 : Nat) : Int) : Int) = (202820348563334409047 : Int) * 9 * ((11 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082P03AtanDown ^ 2)) * q11EdgeS004G029082P03AtanH5)) = N3.frac (202820348563334409047) (((99 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (202820348563334409047 : Int) * ((99 * 2 ^ 64 : Nat) : Int) = (202820348563334409047 : Int) * ((99 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082P03AtanDown ^ 2)) * q11EdgeS004G029082P03AtanH5)) = q11EdgeS004G029082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P03AtanDown ^ 2) 4 1 q11EdgeS004G029082P03AtanH5 q11EdgeS004G029082P03AtanH4 q11EdgeS004G029082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2c8f9475fa411e47 : q11EdgeS004G029082P03AtanH3 = N3.frac (33673151735957450086035461143632698506495) (((693 * 2 ^ 128 : Nat) : Int)) := by simp only [q11EdgeS004G029082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P03AtanH3_exact : hsum (-q11EdgeS004G029082P03AtanDown ^ 2) 3 3 = q11EdgeS004G029082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G029082P03AtanDown = N3.frac (-102109009) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102109009 : Int) * (-102109009 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (10426249718962081 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P03AtanDown ^ 2) = (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) := pow_two q11EdgeS004G029082P03AtanDown
  have hBridge8 : (q11EdgeS004G029082P03AtanDown ^ 2) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P03AtanDown ^ 2)) = N3.frac (-10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P03AtanH3 = N3.frac (33673151735957450086035461143632698506495) (((693 * 2 ^ 128 : Nat) : Int)) := root158SharedFracBridge_2c8f9475fa411e47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P03AtanH4 = N3.frac (202820348563334409047) (((99 * 2 ^ 64 : Nat) : Int)) := root158SharedFracBridge_d505d26177bc6a1e
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10426249718962081 : Int) * (202820348563334409047 : Int) * (((99 * 2 ^ 128 : Nat) : Int) : Int) = (-2114655602208256691232141730336346807 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((99 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P03AtanDown ^ 2)) * q11EdgeS004G029082P03AtanH4) = N3.frac (-2114655602208256691232141730336346807) (((99 * 2 ^ 128 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 128 : Nat) : Int) + (-2114655602208256691232141730336346807 : Int) * 7) * (((693 * 2 ^ 128 : Nat) : Int) : Int) = (33673151735957450086035461143632698506495 : Int) * 7 * ((99 * 2 ^ 128 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082P03AtanDown ^ 2)) * q11EdgeS004G029082P03AtanH4)) = N3.frac (33673151735957450086035461143632698506495) (((693 * 2 ^ 128 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (33673151735957450086035461143632698506495 : Int) * ((693 * 2 ^ 128 : Nat) : Int) = (33673151735957450086035461143632698506495 : Int) * ((693 * 2 ^ 128 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082P03AtanDown ^ 2)) * q11EdgeS004G029082P03AtanH4)) = q11EdgeS004G029082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P03AtanDown ^ 2) 3 2 q11EdgeS004G029082P03AtanH4 q11EdgeS004G029082P03AtanH3 q11EdgeS004G029082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c8032e5471675547 : q11EdgeS004G029082P03AtanH2 = N3.frac (4348276079178851799968628030372797709044975073987924731356453) (((3465 * 2 ^ 192 : Nat) : Int)) := by simp only [q11EdgeS004G029082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P03AtanH2_exact : hsum (-q11EdgeS004G029082P03AtanDown ^ 2) 2 4 = q11EdgeS004G029082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G029082P03AtanDown = N3.frac (-102109009) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102109009 : Int) * (-102109009 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (10426249718962081 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P03AtanDown ^ 2) = (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) := pow_two q11EdgeS004G029082P03AtanDown
  have hBridge8 : (q11EdgeS004G029082P03AtanDown ^ 2) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P03AtanDown ^ 2)) = N3.frac (-10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P03AtanH2 = N3.frac (4348276079178851799968628030372797709044975073987924731356453) (((3465 * 2 ^ 192 : Nat) : Int)) := root158SharedFracBridge_c8032e5471675547
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P03AtanH3 = N3.frac (33673151735957450086035461143632698506495) (((693 * 2 ^ 128 : Nat) : Int)) := root158SharedFracBridge_2c8f9475fa411e47
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10426249718962081 : Int) * (33673151735957450086035461143632698506495 : Int) * (((693 * 2 ^ 192 : Nat) : Int) : Int) = (-351084688823593873914807982023023462791449805130237216095 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((693 * 2 ^ 128 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P03AtanDown ^ 2)) * q11EdgeS004G029082P03AtanH3) = N3.frac (-351084688823593873914807982023023462791449805130237216095) (((693 * 2 ^ 192 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 192 : Nat) : Int) + (-351084688823593873914807982023023462791449805130237216095 : Int) * 5) * (((3465 * 2 ^ 192 : Nat) : Int) : Int) = (4348276079178851799968628030372797709044975073987924731356453 : Int) * 5 * ((693 * 2 ^ 192 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082P03AtanDown ^ 2)) * q11EdgeS004G029082P03AtanH3)) = N3.frac (4348276079178851799968628030372797709044975073987924731356453) (((3465 * 2 ^ 192 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4348276079178851799968628030372797709044975073987924731356453 : Int) * ((3465 * 2 ^ 192 : Nat) : Int) = (4348276079178851799968628030372797709044975073987924731356453 : Int) * ((3465 * 2 ^ 192 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082P03AtanDown ^ 2)) * q11EdgeS004G029082P03AtanH3)) = q11EdgeS004G029082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P03AtanDown ^ 2) 2 3 q11EdgeS004G029082P03AtanH3 q11EdgeS004G029082P03AtanH2 q11EdgeS004G029082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_09ab8d93ab07b13c : q11EdgeS004G029082P03AtanH1 = N3.frac (133694526856851697671174968515705446675353941979807652137543641708677466332467387) (((3465 * 2 ^ 256 : Nat) : Int)) := by simp only [q11EdgeS004G029082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P03AtanH1_exact : hsum (-q11EdgeS004G029082P03AtanDown ^ 2) 1 5 = q11EdgeS004G029082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G029082P03AtanDown = N3.frac (-102109009) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102109009 : Int) * (-102109009 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (10426249718962081 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P03AtanDown ^ 2) = (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) := pow_two q11EdgeS004G029082P03AtanDown
  have hBridge8 : (q11EdgeS004G029082P03AtanDown ^ 2) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P03AtanDown ^ 2)) = N3.frac (-10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P03AtanH1 = N3.frac (133694526856851697671174968515705446675353941979807652137543641708677466332467387) (((3465 * 2 ^ 256 : Nat) : Int)) := root158SharedFracBridge_09ab8d93ab07b13c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P03AtanH2 = N3.frac (4348276079178851799968628030372797709044975073987924731356453) (((3465 * 2 ^ 192 : Nat) : Int)) := root158SharedFracBridge_c8032e5471675547
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10426249718962081 : Int) * (4348276079178851799968628030372797709044975073987924731356453 : Int) * (((3465 * 2 ^ 256 : Nat) : Int) : Int) = (-45336212248508043049519169329086895172890309007199328029867820462198401658693 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((3465 * 2 ^ 192 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P03AtanDown ^ 2)) * q11EdgeS004G029082P03AtanH2) = N3.frac (-45336212248508043049519169329086895172890309007199328029867820462198401658693) (((3465 * 2 ^ 256 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 256 : Nat) : Int) + (-45336212248508043049519169329086895172890309007199328029867820462198401658693 : Int) * 3) * (((3465 * 2 ^ 256 : Nat) : Int) : Int) = (133694526856851697671174968515705446675353941979807652137543641708677466332467387 : Int) * 3 * ((3465 * 2 ^ 256 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082P03AtanDown ^ 2)) * q11EdgeS004G029082P03AtanH2)) = N3.frac (133694526856851697671174968515705446675353941979807652137543641708677466332467387) (((3465 * 2 ^ 256 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (133694526856851697671174968515705446675353941979807652137543641708677466332467387 : Int) * ((3465 * 2 ^ 256 : Nat) : Int) = (133694526856851697671174968515705446675353941979807652137543641708677466332467387 : Int) * ((3465 * 2 ^ 256 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082P03AtanDown ^ 2)) * q11EdgeS004G029082P03AtanH2)) = q11EdgeS004G029082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P03AtanDown ^ 2) 1 4 q11EdgeS004G029082P03AtanH2 q11EdgeS004G029082P03AtanH1 q11EdgeS004G029082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_787ea4e2027b19cd : q11EdgeS004G029082P03AtanH0 = N3.frac (7399801146942885417095445335867135362621516638478841818775851989286637418234058937116124077813083493) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G029082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P03AtanH0_exact : hsum (-q11EdgeS004G029082P03AtanDown ^ 2) 0 6 = q11EdgeS004G029082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G029082P03AtanDown = N3.frac (-102109009) (4294967296) := rfl
  have hInt2 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102109009 : Int) * (-102109009 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (10426249718962081 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge6 : (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P03AtanDown ^ 2) = (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) := pow_two q11EdgeS004G029082P03AtanDown
  have hBridge8 : (q11EdgeS004G029082P03AtanDown ^ 2) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P03AtanDown ^ 2)) = N3.frac (-10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P03AtanH0 = N3.frac (7399801146942885417095445335867135362621516638478841818775851989286637418234058937116124077813083493) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_787ea4e2027b19cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P03AtanH1 = N3.frac (133694526856851697671174968515705446675353941979807652137543641708677466332467387) (((3465 * 2 ^ 256 : Nat) : Int)) := root158SharedFracBridge_09ab8d93ab07b13c
  have hInt20 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10426249718962081 : Int) * (133694526856851697671174968515705446675353941979807652137543641708677466332467387 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1393932523068018403304876010362714476854531486960029090647181817353931595860568713439553422152347 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((3465 * 2 ^ 256 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P03AtanDown ^ 2)) * q11EdgeS004G029082P03AtanH1) = N3.frac (-1393932523068018403304876010362714476854531486960029090647181817353931595860568713439553422152347) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1393932523068018403304876010362714476854531486960029090647181817353931595860568713439553422152347 : Int) * 1) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (7399801146942885417095445335867135362621516638478841818775851989286637418234058937116124077813083493 : Int) * 1 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082P03AtanDown ^ 2)) * q11EdgeS004G029082P03AtanH1)) = N3.frac (7399801146942885417095445335867135362621516638478841818775851989286637418234058937116124077813083493) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7399801146942885417095445335867135362621516638478841818775851989286637418234058937116124077813083493 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (7399801146942885417095445335867135362621516638478841818775851989286637418234058937116124077813083493 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082P03AtanDown ^ 2)) * q11EdgeS004G029082P03AtanH1)) = q11EdgeS004G029082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P03AtanDown ^ 2) 0 5 q11EdgeS004G029082P03AtanH1 q11EdgeS004G029082P03AtanH0 q11EdgeS004G029082P03AtanH1_exact hBridge33
theorem q11EdgeS004G029082P03AtanP0_exact : (q11EdgeS004G029082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G029082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G029082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_428ecf2608eba047 : q11EdgeS004G029082P03AtanP1 = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := by simp only [q11EdgeS004G029082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P03AtanP1_exact : (q11EdgeS004G029082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G029082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G029082P03AtanP1 = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := root158SharedFracBridge_428ecf2608eba047
  have hBridge2 : q11EdgeS004G029082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082P03AtanDown = N3.frac (-102109009) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-102109009 : Int) * (-102109009 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (10426249718962081 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P03AtanDown ^ 2) = (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) := pow_two q11EdgeS004G029082P03AtanDown
  have hBridge10 : (q11EdgeS004G029082P03AtanDown ^ 2) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10426249718962081 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (10426249718962081 : Int) * 1 * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P03AtanP0 * (q11EdgeS004G029082P03AtanDown ^ 2)) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10426249718962081 : Int) * ((1 * 2 ^ 64 : Nat) : Int) = (10426249718962081 : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P03AtanP0 * (q11EdgeS004G029082P03AtanDown ^ 2)) = q11EdgeS004G029082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P03AtanDown ^ 2) 0 q11EdgeS004G029082P03AtanP0 q11EdgeS004G029082P03AtanP1 q11EdgeS004G029082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d76ee6af710f94f5 : q11EdgeS004G029082P03AtanP2 = N3.frac (108706683202156873034811915850561) (((1 * 2 ^ 128 : Nat) : Int)) := by simp only [q11EdgeS004G029082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P03AtanP2_exact : (q11EdgeS004G029082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G029082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G029082P03AtanP2 = N3.frac (108706683202156873034811915850561) (((1 * 2 ^ 128 : Nat) : Int)) := root158SharedFracBridge_d76ee6af710f94f5
  have hBridge2 : q11EdgeS004G029082P03AtanP1 = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := root158SharedFracBridge_428ecf2608eba047
  have hBridge3 : q11EdgeS004G029082P03AtanDown = N3.frac (-102109009) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-102109009 : Int) * (-102109009 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (10426249718962081 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P03AtanDown ^ 2) = (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) := pow_two q11EdgeS004G029082P03AtanDown
  have hBridge10 : (q11EdgeS004G029082P03AtanDown ^ 2) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10426249718962081 : Int) * (10426249718962081 : Int) * (((1 * 2 ^ 128 : Nat) : Int) : Int) = (108706683202156873034811915850561 : Int) * ((1 * 2 ^ 64 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P03AtanP1 * (q11EdgeS004G029082P03AtanDown ^ 2)) = N3.frac (108706683202156873034811915850561) (((1 * 2 ^ 128 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108706683202156873034811915850561 : Int) * ((1 * 2 ^ 128 : Nat) : Int) = (108706683202156873034811915850561 : Int) * ((1 * 2 ^ 128 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P03AtanP1 * (q11EdgeS004G029082P03AtanDown ^ 2)) = q11EdgeS004G029082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P03AtanDown ^ 2) 1 q11EdgeS004G029082P03AtanP1 q11EdgeS004G029082P03AtanP2 q11EdgeS004G029082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ac06e90c32a306c9 : q11EdgeS004G029082P03AtanP3 = N3.frac (1133403025185788068952783828386156239205221577441) (((1 * 2 ^ 192 : Nat) : Int)) := by simp only [q11EdgeS004G029082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P03AtanP3_exact : (q11EdgeS004G029082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G029082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G029082P03AtanP3 = N3.frac (1133403025185788068952783828386156239205221577441) (((1 * 2 ^ 192 : Nat) : Int)) := root158SharedFracBridge_ac06e90c32a306c9
  have hBridge2 : q11EdgeS004G029082P03AtanP2 = N3.frac (108706683202156873034811915850561) (((1 * 2 ^ 128 : Nat) : Int)) := root158SharedFracBridge_d76ee6af710f94f5
  have hBridge3 : q11EdgeS004G029082P03AtanDown = N3.frac (-102109009) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-102109009 : Int) * (-102109009 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (10426249718962081 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P03AtanDown ^ 2) = (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) := pow_two q11EdgeS004G029082P03AtanDown
  have hBridge10 : (q11EdgeS004G029082P03AtanDown ^ 2) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 128 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 128 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108706683202156873034811915850561 : Int) * (10426249718962081 : Int) * (((1 * 2 ^ 192 : Nat) : Int) : Int) = (1133403025185788068952783828386156239205221577441 : Int) * ((1 * 2 ^ 128 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P03AtanP2 * (q11EdgeS004G029082P03AtanDown ^ 2)) = N3.frac (1133403025185788068952783828386156239205221577441) (((1 * 2 ^ 192 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1133403025185788068952783828386156239205221577441 : Int) * ((1 * 2 ^ 192 : Nat) : Int) = (1133403025185788068952783828386156239205221577441 : Int) * ((1 * 2 ^ 192 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P03AtanP2 * (q11EdgeS004G029082P03AtanDown ^ 2)) = q11EdgeS004G029082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P03AtanDown ^ 2) 2 q11EdgeS004G029082P03AtanP2 q11EdgeS004G029082P03AtanP3 q11EdgeS004G029082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_062f253f77488406 : q11EdgeS004G029082P03AtanP4 = N3.frac (11817142972814095267400495117192285102514963596692540192084014721) (((1 * 2 ^ 256 : Nat) : Int)) := by simp only [q11EdgeS004G029082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P03AtanP4_exact : (q11EdgeS004G029082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G029082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G029082P03AtanP4 = N3.frac (11817142972814095267400495117192285102514963596692540192084014721) (((1 * 2 ^ 256 : Nat) : Int)) := root158SharedFracBridge_062f253f77488406
  have hBridge2 : q11EdgeS004G029082P03AtanP3 = N3.frac (1133403025185788068952783828386156239205221577441) (((1 * 2 ^ 192 : Nat) : Int)) := root158SharedFracBridge_ac06e90c32a306c9
  have hBridge3 : q11EdgeS004G029082P03AtanDown = N3.frac (-102109009) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-102109009 : Int) * (-102109009 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (10426249718962081 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P03AtanDown ^ 2) = (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) := pow_two q11EdgeS004G029082P03AtanDown
  have hBridge10 : (q11EdgeS004G029082P03AtanDown ^ 2) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 192 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 192 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1133403025185788068952783828386156239205221577441 : Int) * (10426249718962081 : Int) * (((1 * 2 ^ 256 : Nat) : Int) : Int) = (11817142972814095267400495117192285102514963596692540192084014721 : Int) * ((1 * 2 ^ 192 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P03AtanP3 * (q11EdgeS004G029082P03AtanDown ^ 2)) = N3.frac (11817142972814095267400495117192285102514963596692540192084014721) (((1 * 2 ^ 256 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11817142972814095267400495117192285102514963596692540192084014721 : Int) * ((1 * 2 ^ 256 : Nat) : Int) = (11817142972814095267400495117192285102514963596692540192084014721 : Int) * ((1 * 2 ^ 256 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P03AtanP3 * (q11EdgeS004G029082P03AtanDown ^ 2)) = q11EdgeS004G029082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P03AtanDown ^ 2) 3 q11EdgeS004G029082P03AtanP3 q11EdgeS004G029082P03AtanP4 q11EdgeS004G029082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ee16366d06d5bd47 : q11EdgeS004G029082P03AtanP5 = N3.frac (123208483599237691176587504397642375244715711134508561602489180077674479644794401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G029082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P03AtanP5_exact : (q11EdgeS004G029082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G029082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G029082P03AtanP5 = N3.frac (123208483599237691176587504397642375244715711134508561602489180077674479644794401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee16366d06d5bd47
  have hBridge2 : q11EdgeS004G029082P03AtanP4 = N3.frac (11817142972814095267400495117192285102514963596692540192084014721) (((1 * 2 ^ 256 : Nat) : Int)) := root158SharedFracBridge_062f253f77488406
  have hBridge3 : q11EdgeS004G029082P03AtanDown = N3.frac (-102109009) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-102109009 : Int) * (-102109009 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (10426249718962081 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P03AtanDown ^ 2) = (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) := pow_two q11EdgeS004G029082P03AtanDown
  have hBridge10 : (q11EdgeS004G029082P03AtanDown ^ 2) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 256 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 256 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11817142972814095267400495117192285102514963596692540192084014721 : Int) * (10426249718962081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (123208483599237691176587504397642375244715711134508561602489180077674479644794401 : Int) * ((1 * 2 ^ 256 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P03AtanP4 * (q11EdgeS004G029082P03AtanDown ^ 2)) = N3.frac (123208483599237691176587504397642375244715711134508561602489180077674479644794401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123208483599237691176587504397642375244715711134508561602489180077674479644794401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (123208483599237691176587504397642375244715711134508561602489180077674479644794401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P03AtanP4 * (q11EdgeS004G029082P03AtanDown ^ 2)) = q11EdgeS004G029082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P03AtanDown ^ 2) 4 q11EdgeS004G029082P03AtanP4 q11EdgeS004G029082P03AtanP5 q11EdgeS004G029082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ec9b12a97548ef07 : q11EdgeS004G029082P03AtanP6 = N3.frac (1284602417500296143754504753093105057578455538224150686560537573337989154350643504645372360108481) (((1 * 2 ^ 384 : Nat) : Int)) := by simp only [q11EdgeS004G029082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P03AtanP6_exact : (q11EdgeS004G029082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G029082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G029082P03AtanP6 = N3.frac (1284602417500296143754504753093105057578455538224150686560537573337989154350643504645372360108481) (((1 * 2 ^ 384 : Nat) : Int)) := root158SharedFracBridge_ec9b12a97548ef07
  have hBridge2 : q11EdgeS004G029082P03AtanP5 = N3.frac (123208483599237691176587504397642375244715711134508561602489180077674479644794401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee16366d06d5bd47
  have hBridge3 : q11EdgeS004G029082P03AtanDown = N3.frac (-102109009) (4294967296) := rfl
  have hInt4 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-102109009 : Int) * (-102109009 : Int) * (((1 * 2 ^ 64 : Nat) : Int) : Int) = (10426249718962081 : Int) * 4294967296 * 4294967296 := rfl
  have hBridge8 : (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P03AtanDown ^ 2) = (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanDown) := pow_two q11EdgeS004G029082P03AtanDown
  have hBridge10 : (q11EdgeS004G029082P03AtanDown ^ 2) = N3.frac (10426249718962081) (((1 * 2 ^ 64 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 64 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 64 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 384 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 384 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123208483599237691176587504397642375244715711134508561602489180077674479644794401 : Int) * (10426249718962081 : Int) * (((1 * 2 ^ 384 : Nat) : Int) : Int) = (1284602417500296143754504753093105057578455538224150686560537573337989154350643504645372360108481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 64 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P03AtanP5 * (q11EdgeS004G029082P03AtanDown ^ 2)) = N3.frac (1284602417500296143754504753093105057578455538224150686560537573337989154350643504645372360108481) (((1 * 2 ^ 384 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 384 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 384 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 384 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 384 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1284602417500296143754504753093105057578455538224150686560537573337989154350643504645372360108481 : Int) * ((1 * 2 ^ 384 : Nat) : Int) = (1284602417500296143754504753093105057578455538224150686560537573337989154350643504645372360108481 : Int) * ((1 * 2 ^ 384 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P03AtanP5 * (q11EdgeS004G029082P03AtanDown ^ 2)) = q11EdgeS004G029082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P03AtanDown ^ 2) 5 q11EdgeS004G029082P03AtanP5 q11EdgeS004G029082P03AtanP6 q11EdgeS004G029082P03AtanP5_exact hBridge19
def q11EdgeS004G029082P03AtanSeries : QI := ⟨((-181195407168943757547303962495221651758747417401142621775163538425850387894023268165992430642860377424249155925781662326506099481 : Rat) / (45045 * 2 ^ 416)), ((-181195407162010697510783280984056174005760556861359077053424185063575698208061667674429098816417724500015183093100826587089628391 : Rat) / (45045 * 2 ^ 416))⟩
def q11EdgeS004G029082P03AtanShifted : QI := ⟨((450534892627902237566426505908618492754336167238555819657945002676173013416050696177936010177782007986212689208854756089456871864704192829714999 : Rat) / (4295825958251953125 * 2 ^ 416)), ((450534892628563425696246725104593758760498128884890430084174612979286088467526880428504976823614069938311922713784357886650605662091391979490761 : Rat) / (4295825958251953125 * 2 ^ 416))⟩
def q11EdgeS004G029082P03AtanPositive : QI := ⟨((691408960743300947598264341858270271950143386742562238040125403010737700282927655282863932446228477172416374290382488735679868790225743206674999 : Rat) / (4295825958251953125 * 2 ^ 416)), ((691408960743962135731719481234196312875713188360861713150079438233788036994886872368288320096240183237393494512140334552155798162035205195173321 : Rat) / (4295825958251953125 * 2 ^ 416))⟩
def q11EdgeS004G029082P03AtanValue : QI := ⟨((1045706857717 : Rat) / 1099511627776), ((1045706857719 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b92679d610695450 : q11EdgeS004G029082P03AtanSeries.lo = N3.frac (-181195407168943757547303962495221651758747417401142621775163538425850387894023268165992430642860377424249155925781662326506099481) (((45045 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS004G029082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d08606e7f61fa39 : q11EdgeS004G029082P03AtanSeries.hi = N3.frac (-181195407162010697510783280984056174005760556861359077053424185063575698208061667674429098816417724500015183093100826587089628391) (((45045 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS004G029082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P03AtanSeries_exact : atser q11EdgeS004G029082P03AtanRatio = q11EdgeS004G029082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G029082P03AtanRatio q11EdgeS004G029082P03AtanDown q11EdgeS004G029082P03AtanUp q11EdgeS004G029082P03AtanH0 q11EdgeS004G029082P03AtanP6 q11EdgeS004G029082P03AtanSeries
    q11EdgeS004G029082P03AtanDown_exact q11EdgeS004G029082P03AtanUp_exact q11EdgeS004G029082P03AtanH0_exact q11EdgeS004G029082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P03AtanDown = N3.frac (-102109009) (4294967296) := rfl
  have hBridge5 : q11EdgeS004G029082P03AtanUp = N3.frac (-26139906303) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G029082P03AtanH0 = N3.frac (7399801146942885417095445335867135362621516638478841818775851989286637418234058937116124077813083493) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_787ea4e2027b19cd
  have hBridge7 : q11EdgeS004G029082P03AtanP6 = N3.frac (1284602417500296143754504753093105057578455538224150686560537573337989154350643504645372360108481) (((1 * 2 ^ 384 : Nat) : Int)) := root158SharedFracBridge_ec9b12a97548ef07
  have hInt8 : 0 < (4294967296 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4294967295 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-102109009 : Int) * 1 < (0 : Int) * 4294967296 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102109008 rfl
  have hBridge11 : q11EdgeS004G029082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 352 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 352 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-102109009 : Int) * (7399801146942885417095445335867135362621516638478841818775851989286637418234058937116124077813083493 : Int) * (((3465 * 2 ^ 352 : Nat) : Int) : Int) = (-755586361911401409540167581659065347546138706032085805582959839756737163718198288116520747506532842704488437 : Int) * 4294967296 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanH0) = N3.frac (-755586361911401409540167581659065347546138706032085805582959839756737163718198288116520747506532842704488437) (((3465 * 2 ^ 352 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G029082P03AtanDown) = N3.frac (102109009) (4294967296) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-102109009) (4294967296))
  have hInt18 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 384 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 384 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (102109009 : Int) * (1284602417500296143754504753093105057578455538224150686560537573337989154350643504645372360108481 : Int) * (((1 * 2 ^ 416 : Nat) : Int) : Int) = (131169479809959496445294019624126642162224034758629646471366110120806894603492246771625868126668127405329 : Int) * 4294967296 * ((1 * 2 ^ 384 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G029082P03AtanDown) * q11EdgeS004G029082P03AtanP6) = N3.frac (131169479809959496445294019624126642162224034758629646471366110120806894603492246771625868126668127405329) (((1 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (131169479809959496445294019624126642162224034758629646471366110120806894603492246771625868126668127405329 : Int) * 1 * (((13 * 2 ^ 416 : Nat) : Int) : Int) = (131169479809959496445294019624126642162224034758629646471366110120806894603492246771625868126668127405329 : Int) * ((1 * 2 ^ 416 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G029082P03AtanDown) * q11EdgeS004G029082P03AtanP6) / (13 : Rat)) = N3.frac (131169479809959496445294019624126642162224034758629646471366110120806894603492246771625868126668127405329) (((13 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 352 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 352 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-755586361911401409540167581659065347546138706032085805582959839756737163718198288116520747506532842704488437 : Int) * ((13 * 2 ^ 416 : Nat) : Int) - (131169479809959496445294019624126642162224034758629646471366110120806894603492246771625868126668127405329 : Int) * ((3465 * 2 ^ 352 : Nat) : Int)) * (((45045 * 2 ^ 416 : Nat) : Int) : Int) = (-181195407168943757547303962495221651758747417401142621775163538425850387894023268165992430642860377424249155925781662326506099481 : Int) * ((3465 * 2 ^ 352 : Nat) : Int) * ((13 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanH0) - (((-q11EdgeS004G029082P03AtanDown) * q11EdgeS004G029082P03AtanP6) / (13 : Rat))) = N3.frac (-181195407168943757547303962495221651758747417401142621775163538425850387894023268165992430642860377424249155925781662326506099481) (((45045 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 352 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 352 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-755586361911401409540167581659065347546138706032085805582959839756737163718198288116520747506532842704488437 : Int) * ((13 * 2 ^ 416 : Nat) : Int) + (131169479809959496445294019624126642162224034758629646471366110120806894603492246771625868126668127405329 : Int) * ((3465 * 2 ^ 352 : Nat) : Int)) * (((45045 * 2 ^ 416 : Nat) : Int) : Int) = (-181195407168943757546394958000138632448381529845147424144979325864973084443976701022855238863258176154121788659663852203587169511 : Int) * ((3465 * 2 ^ 352 : Nat) : Int) * ((13 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanH0) + (((-q11EdgeS004G029082P03AtanDown) * q11EdgeS004G029082P03AtanP6) / (13 : Rat))) = N3.frac (-181195407168943757546394958000138632448381529845147424144979325864973084443976701022855238863258176154121788659663852203587169511) (((45045 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-26139906303 : Int) * 4294967296 - (-102109009 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 4294967296 := rfl
  have hBridge44 : (q11EdgeS004G029082P03AtanUp - q11EdgeS004G029082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-181195407168943757546394958000138632448381529845147424144979325864973084443976701022855238863258176154121788659663852203587169511 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 416 : Nat) : Int)) * (((45045 * 2 ^ 416 : Nat) : Int) : Int) = (-181195407162010697510783280984056174005760556861359077053424185063575698208061667674429098816417724500015183093100826587089628391 : Int) * ((45045 * 2 ^ 416 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanH0) + (((-q11EdgeS004G029082P03AtanDown) * q11EdgeS004G029082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G029082P03AtanUp - q11EdgeS004G029082P03AtanDown)) = N3.frac (-181195407162010697510783280984056174005760556861359077053424185063575698208061667674429098816417724500015183093100826587089628391) (((45045 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G029082P03AtanSeries.lo = N3.frac (-181195407168943757547303962495221651758747417401142621775163538425850387894023268165992430642860377424249155925781662326506099481) (((45045 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_b92679d610695450
  have hBridge53 : q11EdgeS004G029082P03AtanSeries.hi = N3.frac (-181195407162010697510783280984056174005760556861359077053424185063575698208061667674429098816417724500015183093100826587089628391) (((45045 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_6d08606e7f61fa39
  have hInt54 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-181195407168943757547303962495221651758747417401142621775163538425850387894023268165992430642860377424249155925781662326506099481 : Int) * ((45045 * 2 ^ 416 : Nat) : Int) = (-181195407168943757547303962495221651758747417401142621775163538425850387894023268165992430642860377424249155925781662326506099481 : Int) * ((45045 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanH0) - (((-q11EdgeS004G029082P03AtanDown) * q11EdgeS004G029082P03AtanP6) / (13 : Rat))) = q11EdgeS004G029082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-181195407162010697510783280984056174005760556861359077053424185063575698208061667674429098816417724500015183093100826587089628391 : Int) * ((45045 * 2 ^ 416 : Nat) : Int) = (-181195407162010697510783280984056174005760556861359077053424185063575698208061667674429098816417724500015183093100826587089628391 : Int) * ((45045 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G029082P03AtanDown * q11EdgeS004G029082P03AtanH0) + (((-q11EdgeS004G029082P03AtanDown) * q11EdgeS004G029082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G029082P03AtanUp - q11EdgeS004G029082P03AtanDown)) = q11EdgeS004G029082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f107ca878bc1d554 : q11EdgeS004G029082P03AtanShifted.lo = N3.frac (450534892627902237566426505908618492754336167238555819657945002676173013416050696177936010177782007986212689208854756089456871864704192829714999) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS004G029082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f5f26be6e55fba5a : q11EdgeS004G029082P03AtanShifted.hi = N3.frac (450534892628563425696246725104593758760498128884890430084174612979286088467526880428504976823614069938311922713784357886650605662091391979490761) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS004G029082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P03AtanShifted_exact : atanS q11EdgeS004G029082P03AtanReduced = q11EdgeS004G029082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G029082P03AtanReduced q11EdgeS004G029082P03AtanRatio q11EdgeS004G029082P03AtanIndex q11EdgeS004G029082P03AtanSeries q11EdgeS004G029082P03AtanShifted
    q11EdgeS004G029082P03AtanIndex_exact q11EdgeS004G029082P03AtanRatio_exact q11EdgeS004G029082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G029082P03AtanSeries.lo = N3.frac (-181195407168943757547303962495221651758747417401142621775163538425850387894023268165992430642860377424249155925781662326506099481) (((45045 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_b92679d610695450
  have hBridge9 : q11EdgeS004G029082P03AtanSeries.hi = N3.frac (-181195407162010697510783280984056174005760556861359077053424185063575698208061667674429098816417724500015183093100826587089628391) (((45045 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_6d08606e7f61fa39
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 416 : Nat) : Int) + (-181195407168943757547303962495221651758747417401142621775163538425850387894023268165992430642860377424249155925781662326506099481 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) = (450534892627902237566426505908618492754336167238555819657945002676173013416050696177936010177782007986212689208854756089456871864704192829714999 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G029082P03AtanSeries.lo) = N3.frac (450534892627902237566426505908618492754336167238555819657945002676173013416050696177936010177782007986212689208854756089456871864704192829714999) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 416 : Nat) : Int) + (-181195407162010697510783280984056174005760556861359077053424185063575698208061667674429098816417724500015183093100826587089628391 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) = (450534892628563425696246725104593758760498128884890430084174612979286088467526880428504976823614069938311922713784357886650605662091391979490761 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G029082P03AtanSeries.hi) = N3.frac (450534892628563425696246725104593758760498128884890430084174612979286088467526880428504976823614069938311922713784357886650605662091391979490761) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G029082P03AtanShifted.lo = N3.frac (450534892627902237566426505908618492754336167238555819657945002676173013416050696177936010177782007986212689208854756089456871864704192829714999) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_f107ca878bc1d554
  have hBridge21 : q11EdgeS004G029082P03AtanShifted.hi = N3.frac (450534892628563425696246725104593758760498128884890430084174612979286088467526880428504976823614069938311922713784357886650605662091391979490761) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_f5f26be6e55fba5a
  have hInt22 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (450534892627902237566426505908618492754336167238555819657945002676173013416050696177936010177782007986212689208854756089456871864704192829714999 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) = (450534892627902237566426505908618492754336167238555819657945002676173013416050696177936010177782007986212689208854756089456871864704192829714999 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G029082P03AtanSeries.lo) = q11EdgeS004G029082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (450534892628563425696246725104593758760498128884890430084174612979286088467526880428504976823614069938311922713784357886650605662091391979490761 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) = (450534892628563425696246725104593758760498128884890430084174612979286088467526880428504976823614069938311922713784357886650605662091391979490761 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G029082P03AtanSeries.hi) = q11EdgeS004G029082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G029082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ca47596e0cbc00ac : q11EdgeS004G029082P03AtanPositive.lo = N3.frac (691408960743300947598264341858270271950143386742562238040125403010737700282927655282863932446228477172416374290382488735679868790225743206674999) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS004G029082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f1a9dd71c6683675 : q11EdgeS004G029082P03AtanPositive.hi = N3.frac (691408960743962135731719481234196312875713188360861713150079438233788036994886872368288320096240183237393494512140334552155798162035205195173321) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := by simp only [q11EdgeS004G029082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P03AtanPositive_exact : atanP q11EdgeS004G029082P03AtanMagnitude = q11EdgeS004G029082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G029082P03AtanMagnitude q11EdgeS004G029082P03AtanReduced q11EdgeS004G029082P03AtanShifted q11EdgeS004G029082P03AtanPositive
    q11EdgeS004G029082P03AtanReduced_exact q11EdgeS004G029082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P03AtanMagnitude = N3.frac (41430368950424635733) (29560721909375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29560721909375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29560721909374999999 rfl
  have hInt7 : (1 : Int) * 29560721909375000000 < (41430368950424635733 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11869647041049635732 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G029082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G029082P03AtanShifted.lo = N3.frac (450534892627902237566426505908618492754336167238555819657945002676173013416050696177936010177782007986212689208854756089456871864704192829714999) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_f107ca878bc1d554
  have hBridge24 : q11EdgeS004G029082P03AtanShifted.hi = N3.frac (450534892628563425696246725104593758760498128884890430084174612979286088467526880428504976823614069938311922713784357886650605662091391979490761) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_f5f26be6e55fba5a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) - (450534892628563425696246725104593758760498128884890430084174612979286088467526880428504976823614069938311922713784357886650605662091391979490761 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) = (691408960743300947598264341858270271950143386742562238040125403010737700282927655282863932446228477172416374290382488735679868790225743206674999 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G029082P03AtanShifted.hi) = N3.frac (691408960743300947598264341858270271950143386742562238040125403010737700282927655282863932446228477172416374290382488735679868790225743206674999) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) - (450534892627902237566426505908618492754336167238555819657945002676173013416050696177936010177782007986212689208854756089456871864704192829714999 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) = (691408960743962135731719481234196312875713188360861713150079438233788036994886872368288320096240183237393494512140334552155798162035205195173321 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G029082P03AtanShifted.lo) = N3.frac (691408960743962135731719481234196312875713188360861713150079438233788036994886872368288320096240183237393494512140334552155798162035205195173321) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G029082P03AtanPositive.lo = N3.frac (691408960743300947598264341858270271950143386742562238040125403010737700282927655282863932446228477172416374290382488735679868790225743206674999) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_ca47596e0cbc00ac
  have hBridge46 : q11EdgeS004G029082P03AtanPositive.hi = N3.frac (691408960743962135731719481234196312875713188360861713150079438233788036994886872368288320096240183237393494512140334552155798162035205195173321) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_f1a9dd71c6683675
  have hInt47 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (691408960743300947598264341858270271950143386742562238040125403010737700282927655282863932446228477172416374290382488735679868790225743206674999 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) = (691408960743300947598264341858270271950143386742562238040125403010737700282927655282863932446228477172416374290382488735679868790225743206674999 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G029082P03AtanShifted.hi) = q11EdgeS004G029082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 416 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (691408960743962135731719481234196312875713188360861713150079438233788036994886872368288320096240183237393494512140334552155798162035205195173321 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) = (691408960743962135731719481234196312875713188360861713150079438233788036994886872368288320096240183237393494512140334552155798162035205195173321 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G029082P03AtanShifted.lo) = q11EdgeS004G029082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G029082P03AtanValue_exact : atanI q11EdgeS004G029082P03AtanArgument = q11EdgeS004G029082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G029082P03AtanArgument q11EdgeS004G029082P03AtanMagnitude q11EdgeS004G029082P03AtanPositive q11EdgeS004G029082P03AtanValue
    q11EdgeS004G029082P03AtanMagnitude_exact q11EdgeS004G029082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P03AtanArgument = N3.frac (41430368950424635733) (29560721909375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29560721909375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29560721909374999999 rfl
  have hInt7 : (0 : Int) * 29560721909375000000 ≤ (41430368950424635733 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41430368950424635733 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G029082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082P03AtanPositive.lo = N3.frac (691408960743300947598264341858270271950143386742562238040125403010737700282927655282863932446228477172416374290382488735679868790225743206674999) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_ca47596e0cbc00ac
  have hBridge10 : q11EdgeS004G029082P03AtanPositive.hi = N3.frac (691408960743962135731719481234196312875713188360861713150079438233788036994886872368288320096240183237393494512140334552155798162035205195173321) (((4295825958251953125 * 2 ^ 416 : Nat) : Int)) := root158SharedFracBridge_f1a9dd71c6683675
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 416) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1045706857717 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) ≤ (691408960743300947598264341858270271950143386742562238040125403010737700282927655282863932446228477172416374290382488735679868790225743206674999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 91902838589653137370474850337265995819465455421874241344841987889328272330133605081806888152567100504868937567643151976102791670602139093172224 rfl
  have hInt13 : (691408960743300947598264341858270271950143386742562238040125403010737700282927655282863932446228477172416374290382488735679868790225743206674999 : Int) * 1099511627776 < ((1045706857717 : Int)+1) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 635081197400501846511093144055706940925419528565578090751764579081755928505795217493770455213081703351570177316809415768409208329397860906827775 rfl
  have hBridge14 : (rdn q11EdgeS004G029082P03AtanPositive.lo) = N3.frac (1045706857717) 1099511627776 := root129_rdn_cert (1045706857717 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 416) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 416 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1045706857719 : Int)-1) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) < (691408960743962135731719481234196312875713188360861713150079438233788036994886872368288320096240183237393494512140334552155798162035205195173321 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 91902843480933571786300901404739296720435378626379757883950375069414495215723691338631865744763375870244968455871447752221469163189951157764095 rfl
  have hInt17 : (691408960743962135731719481234196312875713188360861713150079438233788036994886872368288320096240183237393494512140334552155798162035205195173321 : Int) * 1099511627776 ≤ (1045706857719 : Int) * ((4295825958251953125 * 2 ^ 416 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 635081192509221412095267092988233640024449605361072574212656191901669705620205131236945477620885427986194146428581119992290530836810048842235904 rfl
  have hBridge18 : (rup q11EdgeS004G029082P03AtanPositive.hi) = N3.frac (1045706857719) 1099511627776 := root129_rup_cert (1045706857719 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G029082P03AtanValue.lo = N3.frac (1045706857717) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G029082P03AtanValue.hi = N3.frac (1045706857719) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1045706857717 : Int) * 1099511627776 = (1045706857717 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G029082P03AtanPositive.lo) = q11EdgeS004G029082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1045706857719 : Int) * 1099511627776 = (1045706857719 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G029082P03AtanPositive.hi) = q11EdgeS004G029082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G029082P03 : EV := ⟨⟨((181076374063 : Rat) / 1099511627776), ((45269093517 : Rat) / 274877906944)⟩, ⟨((61897538845 : Rat) / 137438953472), ((990360621523 : Rat) / 2199023255552)⟩, ⟨((1045706857717 : Rat) / 1099511627776), ((1045706857719 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G029082P03AtU_exact : edge q11EdgeS004G029082P03U q11EdgeS004G029082Y = q11EdgeS004G029082P03 := by
  refine q11Edge082_exact q11EdgeS004G029082P03U q11EdgeS004G029082Y q11EdgeS004G029082P03LogArgument q11EdgeS004G029082P03AtanArgument q11EdgeS004G029082P03LogValue q11EdgeS004G029082P03AtanValue q11EdgeS004G029082P03
    q11EdgeS004G029082P03LogArgument_exact q11EdgeS004G029082P03AtanArgument_exact q11EdgeS004G029082P03LogValue_exact q11EdgeS004G029082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P03U = N3.frac (124291106851273907199) (97321037343557911250) := rfl
  have hBridge5 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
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
  have hInt17 : 0 < (97321037343557911250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97321037343557911249 rfl
  have hInt18 : (0 : Int) * 97321037343557911250 ≤ (124291106851273907199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124291106851273907199 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G029082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (77856829874846329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77856829874846328 rfl
  have hInt22 : (0 : Int) * 77856829874846329 ≤ (70945732582500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70945732582500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G029082P03LogValue.lo = N3.frac (61897538845) (68719476736) := rfl
  have hBridge25 : q11EdgeS004G029082P03LogValue.hi = N3.frac (990360621523) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (61897538845 : Int) * (137438953472 : Int) = (61897538845 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P03LogValue.lo) = N3.frac (61897538845) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (990360621523 : Int) * (2199023255552 : Int) = (990360621523 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P03LogValue.hi) = N3.frac (990360621523) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G029082P03AtanValue.lo = N3.frac (1045706857717) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G029082P03AtanValue.hi = N3.frac (1045706857719) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((61897538845 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-75541414627 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P03LogValue.lo) - (1 : Rat)) = N3.frac (-75541414627) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (97321037343557911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13375701523308030243226255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (124291106851273907199 : Int) * (-75541414627 : Int) * (13375701523308030243226255360000 : Int) = (-9389126037100842646865979199773 : Int) * 97321037343557911250 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS004G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P03LogValue.lo) - (1 : Rat))) = N3.frac (-9389126037100842646865979199773) (13375701523308030243226255360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (70945732582500000 : Int) * (1045706857717 : Int) * (2675140304661606048645251072 : Int) = (2318388721477395577004765625 : Int) * 77856829874846329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G029082Y * q11EdgeS004G029082P03AtanValue.lo) = N3.frac (2318388721477395577004765625) (2675140304661606048645251072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13375701523308030243226255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13375701523308030243226255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9389126037100842646865979199773 : Int) * 2675140304661606048645251072 + (2318388721477395577004765625 : Int) * 13375701523308030243226255360000) * (13375701523308030243226255360000 : Int) = (2202817570286135238157848925227 : Int) * 13375701523308030243226255360000 * 2675140304661606048645251072 := rfl
  have hBridge57 : ((q11EdgeS004G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P03AtanValue.lo)) = N3.frac (2202817570286135238157848925227) (13375701523308030243226255360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((990360621523 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1208662634029 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1208662634029) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (97321037343557911250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (214011224372928483891620085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (124291106851273907199 : Int) * (-1208662634029 : Int) * (214011224372928483891620085760000 : Int) = (-150226016593240609029301845474771 : Int) * 97321037343557911250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P03LogValue.hi) - (1 : Rat))) = N3.frac (-150226016593240609029301845474771) (214011224372928483891620085760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (70945732582500000 : Int) * (1045706857719 : Int) * (2675140304661606048645251072 : Int) = (2318388721481829685291171875 : Int) * 77856829874846329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G029082Y * q11EdgeS004G029082P03AtanValue.hi) = N3.frac (2318388721481829685291171875) (2675140304661606048645251072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (214011224372928483891620085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (214011224372928483891620085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-150226016593240609029301845474771 : Int) * 2675140304661606048645251072 + (2318388721481829685291171875 : Int) * 214011224372928483891620085760000) * (214011224372928483891620085760000 : Int) = (35245081125305765793991904525229 : Int) * 214011224372928483891620085760000 * 2675140304661606048645251072 := rfl
  have hBridge77 : ((q11EdgeS004G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P03AtanValue.hi)) = N3.frac (35245081125305765793991904525229) (214011224372928483891620085760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13375701523308030243226255360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (181076374063 : Int) * 13375701523308030243226255360000 ≤ (2202817570286135238157848925227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9318048296855611896912152625152 rfl
  have hInt80 : (2202817570286135238157848925227 : Int) * 1099511627776 < ((181076374063 : Int)+1) * 13375701523308030243226255360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4057653226452418346314102734847 rfl
  have hBridge81 : (rdn ((q11EdgeS004G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P03AtanValue.lo))) = N3.frac (181076374063) 1099511627776 := root129_rdn_cert (181076374063 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (214011224372928483891620085760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((181076374068 : Int)-1) * 214011224372928483891620085760000 < (35245081125305765793991904525229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93050716472077489772538263240703 rfl
  have hInt84 : (35245081125305765793991904525229 : Int) * 1099511627776 ≤ (181076374068 : Int) * 214011224372928483891620085760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120960507900850994119081822519296 rfl
  have hBridge85 : (rup ((q11EdgeS004G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P03AtanValue.hi))) = N3.frac (181076374068) 1099511627776 := root129_rup_cert (181076374068 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G029082P03.g.lo = N3.frac (181076374063) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (181076374063 : Int) * 1099511627776 = (181076374063 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P03AtanValue.lo))) = q11EdgeS004G029082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G029082P03.g.hi = N3.frac (45269093517) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (181076374068 : Int) * 274877906944 = (45269093517 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P03AtanValue.hi))) = q11EdgeS004G029082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G029082P03.l.lo = N3.frac (61897538845) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (61897538845 : Int) * 137438953472 = (61897538845 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P03LogValue.lo) = q11EdgeS004G029082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G029082P03.l.hi = N3.frac (990360621523) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (990360621523 : Int) * 2199023255552 = (990360621523 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P03LogValue.hi) = q11EdgeS004G029082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G029082P03.a.lo = N3.frac (1045706857717) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1045706857717 : Int) * 1099511627776 = (1045706857717 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G029082P03AtanValue.lo = q11EdgeS004G029082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G029082P03.a.hi = N3.frac (1045706857719) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1045706857719 : Int) * 1099511627776 = (1045706857719 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G029082P03AtanValue.hi = q11EdgeS004G029082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G029082P03_exact : edge (q11EdgeS004G029082X - pinnedEdge 3) q11EdgeS004G029082Y = q11EdgeS004G029082P03 := by
  rw [q11EdgeS004G029082P03U_exact]
  exact q11EdgeS004G029082P03AtU_exact

end Li2Lean.P0.Q11Data
end
