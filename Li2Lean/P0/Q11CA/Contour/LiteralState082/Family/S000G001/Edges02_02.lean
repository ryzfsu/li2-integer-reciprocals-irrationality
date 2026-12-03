/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G001.Coordinates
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
def q11EdgeS000G001082P02U : Rat := ((2382998924229441081701 : Rat) / 1250001654522545245000)
def q11EdgeS000G001082P02LogArgument : Rat := ((5678694718480772876813026389420124957053401 : Rat) / 1562504136309100557352723993072110025000000)
def q11EdgeS000G001082P02AtanArgument : Rat := ((2382998924229441081701 : Rat) / 3293266175000000000)
theorem q11EdgeS000G001082P02U_exact : q11EdgeS000G001082X - pinnedEdge 2 = q11EdgeS000G001082P02U := by
  have hBridge1 : q11EdgeS000G001082X = N3.frac (3007999751490713704201) (1250001654522545245000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999751490713704201 : Int) * 32 - (16 : Int) * 1250001654522545245000) * (1250001654522545245000 : Int) = (2382998924229441081701 : Int) * 1250001654522545245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G001082X - pinnedEdge 2) = N3.frac (2382998924229441081701) (1250001654522545245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G001082P02U = N3.frac (2382998924229441081701) (1250001654522545245000) := rfl
  have hInt9 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2382998924229441081701 : Int) * 1250001654522545245000 = (2382998924229441081701 : Int) * 1250001654522545245000 := rfl
  have hBridge12 : (q11EdgeS000G001082X - pinnedEdge 2) = q11EdgeS000G001082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G001082P02LogArgument_exact : q11EdgeS000G001082P02U ^ 2 + q11EdgeS000G001082Y ^ 2 = q11EdgeS000G001082P02LogArgument := by
  have hBridge1 : q11EdgeS000G001082P02U = N3.frac (2382998924229441081701) (1250001654522545245000) := rfl
  have hInt2 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382998924229441081701 : Int) * (2382998924229441081701 : Int) * (1562504136309100557352723993072110025000000 : Int) = (5678683872878673477682401389420124957053401 : Int) * 1250001654522545245000 * 1250001654522545245000 := rfl
  have hBridge6 : (q11EdgeS000G001082P02U * q11EdgeS000G001082P02U) = N3.frac (5678683872878673477682401389420124957053401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P02U ^ 2) = (q11EdgeS000G001082P02U * q11EdgeS000G001082P02U) := pow_two q11EdgeS000G001082P02U
  have hBridge8 : (q11EdgeS000G001082P02U ^ 2) = N3.frac (5678683872878673477682401389420124957053401) (1562504136309100557352723993072110025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
  have hInt10 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62500165452364022294108959722884401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (658653235000000 : Int) * (658653235000000 : Int) * (62500165452364022294108959722884401 : Int) = (433824083975965225000000000000 : Int) * 250000330904509049 * 250000330904509049 := rfl
  have hBridge14 : (q11EdgeS000G001082Y * q11EdgeS000G001082Y) = N3.frac (433824083975965225000000000000) (62500165452364022294108959722884401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G001082Y ^ 2) = (q11EdgeS000G001082Y * q11EdgeS000G001082Y) := pow_two q11EdgeS000G001082Y
  have hBridge16 : (q11EdgeS000G001082Y ^ 2) = N3.frac (433824083975965225000000000000) (62500165452364022294108959722884401) := hBridge15.trans hBridge14
  have hInt17 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62500165452364022294108959722884401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5678683872878673477682401389420124957053401 : Int) * 62500165452364022294108959722884401 + (433824083975965225000000000000 : Int) * 1562504136309100557352723993072110025000000) * (1562504136309100557352723993072110025000000 : Int) = (5678694718480772876813026389420124957053401 : Int) * 1562504136309100557352723993072110025000000 * 62500165452364022294108959722884401 := rfl
  have hBridge21 : ((q11EdgeS000G001082P02U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = N3.frac (5678694718480772876813026389420124957053401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G001082P02LogArgument = N3.frac (5678694718480772876813026389420124957053401) (1562504136309100557352723993072110025000000) := rfl
  have hInt23 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5678694718480772876813026389420124957053401 : Int) * 1562504136309100557352723993072110025000000 = (5678694718480772876813026389420124957053401 : Int) * 1562504136309100557352723993072110025000000 := rfl
  have hBridge26 : ((q11EdgeS000G001082P02U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = q11EdgeS000G001082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G001082P02AtanArgument_exact : q11EdgeS000G001082P02U / q11EdgeS000G001082Y = q11EdgeS000G001082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G001082P02U = N3.frac (2382998924229441081701) (1250001654522545245000) := rfl
  have hBridge2 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (658653235000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2382998924229441081701 : Int) * 250000330904509049 * (3293266175000000000 : Int) = (2382998924229441081701 : Int) * 1250001654522545245000 * (658653235000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G001082P02U / q11EdgeS000G001082Y) = N3.frac (2382998924229441081701) (3293266175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G001082P02AtanArgument = N3.frac (2382998924229441081701) (3293266175000000000) := rfl
  have hInt10 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2382998924229441081701 : Int) * 3293266175000000000 = (2382998924229441081701 : Int) * 3293266175000000000 := rfl
  have hBridge13 : (q11EdgeS000G001082P02U / q11EdgeS000G001082Y) = q11EdgeS000G001082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G001082P02LogK : Int := 2
def q11EdgeS000G001082P02LogDown : Rat := ((7804717931 : Rat) / 8589934592)
def q11EdgeS000G001082P02LogUp : Rat := ((999003895169 : Rat) / 1099511627776)
def q11EdgeS000G001082P02LogY : Rat := ((-785216661 : Rat) / 16394652523)
theorem q11EdgeS000G001082P02LogK_exact : logRed q11EdgeS000G001082P02LogArgument = q11EdgeS000G001082P02LogK := by
  have hBridge1 : q11EdgeS000G001082P02LogArgument = N3.frac (5678694718480772876813026389420124957053401) (1562504136309100557352723993072110025000000) := rfl
  have hInt2 : (1562504136309100557352723993072110025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (158223497486864017703240971584842290506601 : Int) * 5678694718480772876813026389420124957053401 + (-575040359023065806660681449496397926075860 : Int) * 1562504136309100557352723993072110025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G001082P02LogArgument.num = (5678694718480772876813026389420124957053401 : Int) ∧ q11EdgeS000G001082P02LogArgument.den = (1562504136309100557352723993072110025000000 : Nat) := N3.canonical hInt2 (158223497486864017703240971584842290506601) (-575040359023065806660681449496397926075860) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5678694718480772876813026389420124957053401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5678694718480772876813026389420124957053401 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5678694718480772876813026389420124957053401 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562504136309100557352723993072110025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562504136309100557352723993072110025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562504136309100557352723993072110025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6250016545236402229410895972288440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5678694718480772876813026389420124957053401 : Int) * 1 * (6250016545236402229410895972288440100000000 : Int) = (5678694718480772876813026389420124957053401 : Int) * 1562504136309100557352723993072110025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G001082P02LogArgument / pow2z (2 : Int)) = N3.frac (5678694718480772876813026389420124957053401) (6250016545236402229410895972288440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6250016545236402229410895972288440100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250016545236402229410895972288440099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5678694718480772876813026389420124957053401 : Int) * 3 ≤ (4 : Int) * 6250016545236402229410895972288440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7963982025503290287204504720893385528839797 rfl
  have hBridge42 : (q11EdgeS000G001082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6250016545236402229410895972288440100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250016545236402229410895972288440099999999 rfl
  have hInt45 : (2 : Int) * 6250016545236402229410895972288440100000000 ≤ (5678694718480772876813026389420124957053401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4536051064969514171617287223683494671160203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G001082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G001082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G001082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5678694718480772876813026389420124957053401 : Int) - (Nat.log2 1562504136309100557352723993072110025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G001082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G001082P02LogDown_exact : rdn (q11EdgeS000G001082P02LogArgument / pow2z q11EdgeS000G001082P02LogK) = q11EdgeS000G001082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G001082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G001082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P02LogArgument = N3.frac (5678694718480772876813026389420124957053401) (1562504136309100557352723993072110025000000) := rfl
  have hInt10 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250016545236402229410895972288440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5678694718480772876813026389420124957053401 : Int) * 1 * (6250016545236402229410895972288440100000000 : Int) = (5678694718480772876813026389420124957053401 : Int) * 1562504136309100557352723993072110025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P02LogArgument / pow2z q11EdgeS000G001082P02LogK) = N3.frac (5678694718480772876813026389420124957053401) (6250016545236402229410895972288440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250016545236402229410895972288440100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (999003895168 : Int) * 6250016545236402229410895972288440100000000 ≤ (5678694718480772876813026389420124957053401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4156352975356766335171409544459589266866176 rfl
  have hInt18 : (5678694718480772876813026389420124957053401 : Int) * 1099511627776 < ((999003895168 : Int)+1) * 6250016545236402229410895972288440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2093663569879635894239486427828850833133823 rfl
  have hBridge19 : (rdn (q11EdgeS000G001082P02LogArgument / pow2z q11EdgeS000G001082P02LogK)) = N3.frac (999003895168) 1099511627776 := root129_rdn_cert (999003895168 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082P02LogDown = N3.frac (7804717931) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (999003895168 : Int) * 8589934592 = (7804717931 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G001082P02LogArgument / pow2z q11EdgeS000G001082P02LogK)) = q11EdgeS000G001082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082P02LogUp_exact : rup (q11EdgeS000G001082P02LogArgument / pow2z q11EdgeS000G001082P02LogK) = q11EdgeS000G001082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G001082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G001082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P02LogArgument = N3.frac (5678694718480772876813026389420124957053401) (1562504136309100557352723993072110025000000) := rfl
  have hInt10 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250016545236402229410895972288440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5678694718480772876813026389420124957053401 : Int) * 1 * (6250016545236402229410895972288440100000000 : Int) = (5678694718480772876813026389420124957053401 : Int) * 1562504136309100557352723993072110025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P02LogArgument / pow2z q11EdgeS000G001082P02LogK) = N3.frac (5678694718480772876813026389420124957053401) (6250016545236402229410895972288440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250016545236402229410895972288440100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((999003895169 : Int)-1) * 6250016545236402229410895972288440100000000 < (5678694718480772876813026389420124957053401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4156352975356766335171409544459589266866175 rfl
  have hInt18 : (5678694718480772876813026389420124957053401 : Int) * 1099511627776 ≤ (999003895169 : Int) * 6250016545236402229410895972288440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2093663569879635894239486427828850833133824 rfl
  have hBridge19 : (rup (q11EdgeS000G001082P02LogArgument / pow2z q11EdgeS000G001082P02LogK)) = N3.frac (999003895169) 1099511627776 := root129_rup_cert (999003895169 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082P02LogUp = N3.frac (999003895169) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (999003895169 : Int) * 1099511627776 = (999003895169 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G001082P02LogArgument / pow2z q11EdgeS000G001082P02LogK)) = q11EdgeS000G001082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082P02LogY_exact : logCoordinate q11EdgeS000G001082P02LogDown = q11EdgeS000G001082P02LogY := by
  have hBridge1 : q11EdgeS000G001082P02LogDown = N3.frac (7804717931) (8589934592) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((7804717931 : Int) * 1 - (1 : Int) * 8589934592) * (8589934592 : Int) = (-785216661 : Int) * 8589934592 * 1 := rfl
  have hBridge7 : (q11EdgeS000G001082P02LogDown - (1 : Rat)) = N3.frac (-785216661) (8589934592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((7804717931 : Int) * 1 + (1 : Int) * 8589934592) * (8589934592 : Int) = (16394652523 : Int) * 8589934592 * 1 := rfl
  have hBridge13 : (q11EdgeS000G001082P02LogDown + (1 : Rat)) = N3.frac (16394652523) (8589934592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-785216661 : Int) * 8589934592 * (16394652523 : Int) = (-785216661 : Int) * 8589934592 * (16394652523 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G001082P02LogDown - (1 : Rat)) / (q11EdgeS000G001082P02LogDown + (1 : Rat))) = N3.frac (-785216661) (16394652523) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G001082P02LogDown = ((q11EdgeS000G001082P02LogDown - (1 : Rat)) / (q11EdgeS000G001082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G001082P02LogDown = N3.frac (-785216661) (16394652523) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G001082P02LogY = N3.frac (-785216661) (16394652523) := rfl
  have hInt23 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-785216661 : Int) * 16394652523 = (-785216661 : Int) * 16394652523 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G001082P02LogDown = q11EdgeS000G001082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G001082P02LogH0 : Rat := ((540524396452718583680311604381408001927970800213219691404492563425871903534280872201012374415393207396908 : Rat) / 540110840264100037075263891739120707726681462375614472127926096103085158105056668141543239339986287379865)
def q11EdgeS000G001082P02LogH1 : Rat := ((2012226049044047515980440333908688485481718305842645391802792815510463977092623714049 : Rat) / 6028367442939520074570206544423573350324551487721675079656079658580383693821140699555)
def q11EdgeS000G001082P02LogH2 : Rat := ((1497670594936343060138600193789943704308863970736138570125810528 : Rat) / 7476081516346876580486792452777056399277968753343126736252892265)
def q11EdgeS000G001082P02LogH3 : Rat := ((796117474100471597281867415869646734660615 : Rat) / 5562878709842851653339603791084296995037757)
def q11EdgeS000G001082P02LogH4 : Rat := ((2962180031691420821108 : Rat) / 26609678503641116287371)
def q11EdgeS000G001082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082P02LogP1 : Rat := ((616565204711988921 : Rat) / 268784631349910265529)
def q11EdgeS000G001082P02LogP2 : Rat := ((380152651661536805151137991626744241 : Rat) / 72245178049907164329085763520575285649841)
def q11EdgeS000G001082P02LogP3 : Rat := ((234388897493500855493306093740839835388422830892553961 : Rat) / 19418393548952926183082577799420925712410308450241887626630889)
def q11EdgeS000G001082P02LogP4 : Rat := ((144516038565297741862182070937019964642854749999545822303928005626666081 : Rat) / 5219365751462787943350828176990106796817793495862922146888380656779552981663325281)
def q11EdgeS000G001082P02LogP5 : Rat := ((89103560902178487897296355724617729044088829657363273648070501302749954859457435838488601 : Rat) / 1402885299387272823572114004517196643445925876300297330202405444423597813259887449718294128155808538649)
def q11EdgeS000G001082P02LogP6 : Rat := ((54938155268218851618807906763213089059688104291384604174829289751829741633386199950258441715311833296789521 : Rat) / 377074008022016619595490059293371014563523538069598524018227749644561226302242118465333715801408643199341224361357048930321)
theorem q11EdgeS000G001082P02LogH6_exact : hsum (q11EdgeS000G001082P02LogY ^ 2) 6 0 = q11EdgeS000G001082P02LogH6 := by
  have hBridge1 : q11EdgeS000G001082P02LogY = N3.frac (-785216661) (16394652523) := rfl
  have hInt2 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-785216661 : Int) * (-785216661 : Int) * (268784631349910265529 : Int) = (616565204711988921 : Int) * 16394652523 * 16394652523 := rfl
  have hBridge6 : (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) = N3.frac (616565204711988921) (268784631349910265529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P02LogY ^ 2) = (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) := pow_two q11EdgeS000G001082P02LogY
  have hBridge8 : (q11EdgeS000G001082P02LogY ^ 2) = N3.frac (616565204711988921) (268784631349910265529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G001082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G001082P02LogH5_exact : hsum (q11EdgeS000G001082P02LogY ^ 2) 5 1 = q11EdgeS000G001082P02LogH5 := by
  have hBridge1 : q11EdgeS000G001082P02LogY = N3.frac (-785216661) (16394652523) := rfl
  have hInt2 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-785216661 : Int) * (-785216661 : Int) * (268784631349910265529 : Int) = (616565204711988921 : Int) * 16394652523 * 16394652523 := rfl
  have hBridge6 : (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) = N3.frac (616565204711988921) (268784631349910265529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P02LogY ^ 2) = (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) := pow_two q11EdgeS000G001082P02LogY
  have hBridge8 : (q11EdgeS000G001082P02LogY ^ 2) = N3.frac (616565204711988921) (268784631349910265529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (616565204711988921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 268784631349910265529 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G001082P02LogY ^ 2) * q11EdgeS000G001082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082P02LogY ^ 2) * q11EdgeS000G001082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082P02LogY ^ 2) * q11EdgeS000G001082P02LogH6)) = q11EdgeS000G001082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P02LogY ^ 2) 5 0 q11EdgeS000G001082P02LogH6 q11EdgeS000G001082P02LogH5 q11EdgeS000G001082P02LogH6_exact hBridge32
theorem q11EdgeS000G001082P02LogH4_exact : hsum (q11EdgeS000G001082P02LogY ^ 2) 4 2 = q11EdgeS000G001082P02LogH4 := by
  have hBridge1 : q11EdgeS000G001082P02LogY = N3.frac (-785216661) (16394652523) := rfl
  have hInt2 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-785216661 : Int) * (-785216661 : Int) * (268784631349910265529 : Int) = (616565204711988921 : Int) * 16394652523 * 16394652523 := rfl
  have hBridge6 : (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) = N3.frac (616565204711988921) (268784631349910265529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P02LogY ^ 2) = (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) := pow_two q11EdgeS000G001082P02LogY
  have hBridge8 : (q11EdgeS000G001082P02LogY ^ 2) = N3.frac (616565204711988921) (268784631349910265529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P02LogH4 = N3.frac (2962180031691420821108) (26609678503641116287371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2956630944849012920819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (616565204711988921 : Int) * (1 : Int) * (2956630944849012920819 : Int) = (616565204711988921 : Int) * 268784631349910265529 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G001082P02LogY ^ 2) * q11EdgeS000G001082P02LogH5) = N3.frac (616565204711988921) (2956630944849012920819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2956630944849012920819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26609678503641116287371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2956630944849012920819 + (616565204711988921 : Int) * 9) * (26609678503641116287371 : Int) = (2962180031691420821108 : Int) * 9 * 2956630944849012920819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082P02LogY ^ 2) * q11EdgeS000G001082P02LogH5)) = N3.frac (2962180031691420821108) (26609678503641116287371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26609678503641116287371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26609678503641116287371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2962180031691420821108 : Int) * 26609678503641116287371 = (2962180031691420821108 : Int) * 26609678503641116287371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082P02LogY ^ 2) * q11EdgeS000G001082P02LogH5)) = q11EdgeS000G001082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P02LogY ^ 2) 4 1 q11EdgeS000G001082P02LogH5 q11EdgeS000G001082P02LogH4 q11EdgeS000G001082P02LogH5_exact hBridge32
theorem q11EdgeS000G001082P02LogH3_exact : hsum (q11EdgeS000G001082P02LogY ^ 2) 3 3 = q11EdgeS000G001082P02LogH3 := by
  have hBridge1 : q11EdgeS000G001082P02LogY = N3.frac (-785216661) (16394652523) := rfl
  have hInt2 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-785216661 : Int) * (-785216661 : Int) * (268784631349910265529 : Int) = (616565204711988921 : Int) * 16394652523 * 16394652523 := rfl
  have hBridge6 : (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) = N3.frac (616565204711988921) (268784631349910265529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P02LogY ^ 2) = (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) := pow_two q11EdgeS000G001082P02LogY
  have hBridge8 : (q11EdgeS000G001082P02LogY ^ 2) = N3.frac (616565204711988921) (268784631349910265529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P02LogH3 = N3.frac (796117474100471597281867415869646734660615) (5562878709842851653339603791084296995037757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P02LogH4 = N3.frac (2962180031691420821108) (26609678503641116287371) := rfl
  have hInt19 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26609678503641116287371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (794696958548978807619943398726328142148251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (616565204711988921 : Int) * (2962180031691420821108 : Int) * (794696958548978807619943398726328142148251 : Int) = (202930793070398523132002449045513216052 : Int) * 268784631349910265529 * 26609678503641116287371 := rfl
  have hBridge23 : ((q11EdgeS000G001082P02LogY ^ 2) * q11EdgeS000G001082P02LogH4) = N3.frac (202930793070398523132002449045513216052) (794696958548978807619943398726328142148251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (794696958548978807619943398726328142148251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5562878709842851653339603791084296995037757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 794696958548978807619943398726328142148251 + (202930793070398523132002449045513216052 : Int) * 7) * (5562878709842851653339603791084296995037757 : Int) = (796117474100471597281867415869646734660615 : Int) * 7 * 794696958548978807619943398726328142148251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082P02LogY ^ 2) * q11EdgeS000G001082P02LogH4)) = N3.frac (796117474100471597281867415869646734660615) (5562878709842851653339603791084296995037757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5562878709842851653339603791084296995037757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5562878709842851653339603791084296995037757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (796117474100471597281867415869646734660615 : Int) * 5562878709842851653339603791084296995037757 = (796117474100471597281867415869646734660615 : Int) * 5562878709842851653339603791084296995037757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082P02LogY ^ 2) * q11EdgeS000G001082P02LogH4)) = q11EdgeS000G001082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P02LogY ^ 2) 3 2 q11EdgeS000G001082P02LogH4 q11EdgeS000G001082P02LogH3 q11EdgeS000G001082P02LogH4_exact hBridge32
theorem q11EdgeS000G001082P02LogH2_exact : hsum (q11EdgeS000G001082P02LogY ^ 2) 2 4 = q11EdgeS000G001082P02LogH2 := by
  have hBridge1 : q11EdgeS000G001082P02LogY = N3.frac (-785216661) (16394652523) := rfl
  have hInt2 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-785216661 : Int) * (-785216661 : Int) * (268784631349910265529 : Int) = (616565204711988921 : Int) * 16394652523 * 16394652523 := rfl
  have hBridge6 : (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) = N3.frac (616565204711988921) (268784631349910265529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P02LogY ^ 2) = (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) := pow_two q11EdgeS000G001082P02LogY
  have hBridge8 : (q11EdgeS000G001082P02LogY ^ 2) = N3.frac (616565204711988921) (268784631349910265529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P02LogH2 = N3.frac (1497670594936343060138600193789943704308863970736138570125810528) (7476081516346876580486792452777056399277968753343126736252892265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P02LogH3 = N3.frac (796117474100471597281867415869646734660615) (5562878709842851653339603791084296995037757) := rfl
  have hInt19 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5562878709842851653339603791084296995037757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1495216303269375316097358490555411279855593750668625347250578453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (616565204711988921 : Int) * (796117474100471597281867415869646734660615 : Int) * (1495216303269375316097358490555411279855593750668625347250578453 : Int) = (490858333393548808248340646906484890654044013502644575046415 : Int) * 268784631349910265529 * 5562878709842851653339603791084296995037757 := rfl
  have hBridge23 : ((q11EdgeS000G001082P02LogY ^ 2) * q11EdgeS000G001082P02LogH3) = N3.frac (490858333393548808248340646906484890654044013502644575046415) (1495216303269375316097358490555411279855593750668625347250578453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1495216303269375316097358490555411279855593750668625347250578453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7476081516346876580486792452777056399277968753343126736252892265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1495216303269375316097358490555411279855593750668625347250578453 + (490858333393548808248340646906484890654044013502644575046415 : Int) * 5) * (7476081516346876580486792452777056399277968753343126736252892265 : Int) = (1497670594936343060138600193789943704308863970736138570125810528 : Int) * 5 * 1495216303269375316097358490555411279855593750668625347250578453 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082P02LogY ^ 2) * q11EdgeS000G001082P02LogH3)) = N3.frac (1497670594936343060138600193789943704308863970736138570125810528) (7476081516346876580486792452777056399277968753343126736252892265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7476081516346876580486792452777056399277968753343126736252892265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7476081516346876580486792452777056399277968753343126736252892265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1497670594936343060138600193789943704308863970736138570125810528 : Int) * 7476081516346876580486792452777056399277968753343126736252892265 = (1497670594936343060138600193789943704308863970736138570125810528 : Int) * 7476081516346876580486792452777056399277968753343126736252892265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082P02LogY ^ 2) * q11EdgeS000G001082P02LogH3)) = q11EdgeS000G001082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P02LogY ^ 2) 2 3 q11EdgeS000G001082P02LogH3 q11EdgeS000G001082P02LogH2 q11EdgeS000G001082P02LogH3_exact hBridge32
theorem q11EdgeS000G001082P02LogH1_exact : hsum (q11EdgeS000G001082P02LogY ^ 2) 1 5 = q11EdgeS000G001082P02LogH1 := by
  have hBridge1 : q11EdgeS000G001082P02LogY = N3.frac (-785216661) (16394652523) := rfl
  have hInt2 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-785216661 : Int) * (-785216661 : Int) * (268784631349910265529 : Int) = (616565204711988921 : Int) * 16394652523 * 16394652523 := rfl
  have hBridge6 : (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) = N3.frac (616565204711988921) (268784631349910265529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P02LogY ^ 2) = (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) := pow_two q11EdgeS000G001082P02LogY
  have hBridge8 : (q11EdgeS000G001082P02LogY ^ 2) = N3.frac (616565204711988921) (268784631349910265529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P02LogH1 = N3.frac (2012226049044047515980440333908688485481718305842645391802792815510463977092623714049) (6028367442939520074570206544423573350324551487721675079656079658580383693821140699555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P02LogH2 = N3.frac (1497670594936343060138600193789943704308863970736138570125810528) (7476081516346876580486792452777056399277968753343126736252892265) := rfl
  have hInt19 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7476081516346876580486792452777056399277968753343126736252892265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2009455814313173358190068848141191116774850495907225026552026552860127897940380233185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (616565204711988921 : Int) * (1497670594936343060138600193789943704308863970736138570125810528 : Int) * (2009455814313173358190068848141191116774850495907225026552026552860127897940380233185 : Int) = (923411576958052596790495255832456235622603311806788416922087550112026384081160288 : Int) * 268784631349910265529 * 7476081516346876580486792452777056399277968753343126736252892265 := rfl
  have hBridge23 : ((q11EdgeS000G001082P02LogY ^ 2) * q11EdgeS000G001082P02LogH2) = N3.frac (923411576958052596790495255832456235622603311806788416922087550112026384081160288) (2009455814313173358190068848141191116774850495907225026552026552860127897940380233185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2009455814313173358190068848141191116774850495907225026552026552860127897940380233185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6028367442939520074570206544423573350324551487721675079656079658580383693821140699555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2009455814313173358190068848141191116774850495907225026552026552860127897940380233185 + (923411576958052596790495255832456235622603311806788416922087550112026384081160288 : Int) * 3) * (6028367442939520074570206544423573350324551487721675079656079658580383693821140699555 : Int) = (2012226049044047515980440333908688485481718305842645391802792815510463977092623714049 : Int) * 3 * 2009455814313173358190068848141191116774850495907225026552026552860127897940380233185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082P02LogY ^ 2) * q11EdgeS000G001082P02LogH2)) = N3.frac (2012226049044047515980440333908688485481718305842645391802792815510463977092623714049) (6028367442939520074570206544423573350324551487721675079656079658580383693821140699555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6028367442939520074570206544423573350324551487721675079656079658580383693821140699555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6028367442939520074570206544423573350324551487721675079656079658580383693821140699555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2012226049044047515980440333908688485481718305842645391802792815510463977092623714049 : Int) * 6028367442939520074570206544423573350324551487721675079656079658580383693821140699555 = (2012226049044047515980440333908688485481718305842645391802792815510463977092623714049 : Int) * 6028367442939520074570206544423573350324551487721675079656079658580383693821140699555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082P02LogY ^ 2) * q11EdgeS000G001082P02LogH2)) = q11EdgeS000G001082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P02LogY ^ 2) 1 4 q11EdgeS000G001082P02LogH2 q11EdgeS000G001082P02LogH1 q11EdgeS000G001082P02LogH2_exact hBridge32
theorem q11EdgeS000G001082P02LogH0_exact : hsum (q11EdgeS000G001082P02LogY ^ 2) 0 6 = q11EdgeS000G001082P02LogH0 := by
  have hBridge1 : q11EdgeS000G001082P02LogY = N3.frac (-785216661) (16394652523) := rfl
  have hInt2 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-785216661 : Int) * (-785216661 : Int) * (268784631349910265529 : Int) = (616565204711988921 : Int) * 16394652523 * 16394652523 := rfl
  have hBridge6 : (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) = N3.frac (616565204711988921) (268784631349910265529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P02LogY ^ 2) = (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) := pow_two q11EdgeS000G001082P02LogY
  have hBridge8 : (q11EdgeS000G001082P02LogY ^ 2) = N3.frac (616565204711988921) (268784631349910265529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082P02LogH0 = N3.frac (540524396452718583680311604381408001927970800213219691404492563425871903534280872201012374415393207396908) (540110840264100037075263891739120707726681462375614472127926096103085158105056668141543239339986287379865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082P02LogH1 = N3.frac (2012226049044047515980440333908688485481718305842645391802792815510463977092623714049) (6028367442939520074570206544423573350324551487721675079656079658580383693821140699555) := rfl
  have hInt19 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6028367442939520074570206544423573350324551487721675079656079658580383693821140699555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (540110840264100037075263891739120707726681462375614472127926096103085158105056668141543239339986287379865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (616565204711988921 : Int) * (2012226049044047515980440333908688485481718305842645391802792815510463977092623714049 : Int) * (540110840264100037075263891739120707726681462375614472127926096103085158105056668141543239339986287379865 : Int) = (413556188618546605047712642287294201289337837605219276566467322786745429224204059469135075406920017043 : Int) * 268784631349910265529 * 6028367442939520074570206544423573350324551487721675079656079658580383693821140699555 := rfl
  have hBridge23 : ((q11EdgeS000G001082P02LogY ^ 2) * q11EdgeS000G001082P02LogH1) = N3.frac (413556188618546605047712642287294201289337837605219276566467322786745429224204059469135075406920017043) (540110840264100037075263891739120707726681462375614472127926096103085158105056668141543239339986287379865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (540110840264100037075263891739120707726681462375614472127926096103085158105056668141543239339986287379865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (540110840264100037075263891739120707726681462375614472127926096103085158105056668141543239339986287379865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 540110840264100037075263891739120707726681462375614472127926096103085158105056668141543239339986287379865 + (413556188618546605047712642287294201289337837605219276566467322786745429224204059469135075406920017043 : Int) * 1) * (540110840264100037075263891739120707726681462375614472127926096103085158105056668141543239339986287379865 : Int) = (540524396452718583680311604381408001927970800213219691404492563425871903534280872201012374415393207396908 : Int) * 1 * 540110840264100037075263891739120707726681462375614472127926096103085158105056668141543239339986287379865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082P02LogY ^ 2) * q11EdgeS000G001082P02LogH1)) = N3.frac (540524396452718583680311604381408001927970800213219691404492563425871903534280872201012374415393207396908) (540110840264100037075263891739120707726681462375614472127926096103085158105056668141543239339986287379865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (540110840264100037075263891739120707726681462375614472127926096103085158105056668141543239339986287379865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (540110840264100037075263891739120707726681462375614472127926096103085158105056668141543239339986287379865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (540524396452718583680311604381408001927970800213219691404492563425871903534280872201012374415393207396908 : Int) * 540110840264100037075263891739120707726681462375614472127926096103085158105056668141543239339986287379865 = (540524396452718583680311604381408001927970800213219691404492563425871903534280872201012374415393207396908 : Int) * 540110840264100037075263891739120707726681462375614472127926096103085158105056668141543239339986287379865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082P02LogY ^ 2) * q11EdgeS000G001082P02LogH1)) = q11EdgeS000G001082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082P02LogY ^ 2) 0 5 q11EdgeS000G001082P02LogH1 q11EdgeS000G001082P02LogH0 q11EdgeS000G001082P02LogH1_exact hBridge32
theorem q11EdgeS000G001082P02LogP0_exact : (q11EdgeS000G001082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G001082P02LogP0 := by
  have hBridge1 : q11EdgeS000G001082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G001082P02LogP1_exact : (q11EdgeS000G001082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G001082P02LogP1 := by
  have hBridge1 : q11EdgeS000G001082P02LogP1 = N3.frac (616565204711988921) (268784631349910265529) := rfl
  have hBridge2 : q11EdgeS000G001082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082P02LogY = N3.frac (-785216661) (16394652523) := rfl
  have hInt4 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-785216661 : Int) * (-785216661 : Int) * (268784631349910265529 : Int) = (616565204711988921 : Int) * 16394652523 * 16394652523 := rfl
  have hBridge8 : (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) = N3.frac (616565204711988921) (268784631349910265529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P02LogY ^ 2) = (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) := pow_two q11EdgeS000G001082P02LogY
  have hBridge10 : (q11EdgeS000G001082P02LogY ^ 2) = N3.frac (616565204711988921) (268784631349910265529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (616565204711988921 : Int) * (268784631349910265529 : Int) = (616565204711988921 : Int) * 1 * 268784631349910265529 := rfl
  have hBridge15 : (q11EdgeS000G001082P02LogP0 * (q11EdgeS000G001082P02LogY ^ 2)) = N3.frac (616565204711988921) (268784631349910265529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (616565204711988921 : Int) * 268784631349910265529 = (616565204711988921 : Int) * 268784631349910265529 := rfl
  have hBridge19 : (q11EdgeS000G001082P02LogP0 * (q11EdgeS000G001082P02LogY ^ 2)) = q11EdgeS000G001082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P02LogY ^ 2) 0 q11EdgeS000G001082P02LogP0 q11EdgeS000G001082P02LogP1 q11EdgeS000G001082P02LogP0_exact hBridge19
theorem q11EdgeS000G001082P02LogP2_exact : (q11EdgeS000G001082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G001082P02LogP2 := by
  have hBridge1 : q11EdgeS000G001082P02LogP2 = N3.frac (380152651661536805151137991626744241) (72245178049907164329085763520575285649841) := rfl
  have hBridge2 : q11EdgeS000G001082P02LogP1 = N3.frac (616565204711988921) (268784631349910265529) := rfl
  have hBridge3 : q11EdgeS000G001082P02LogY = N3.frac (-785216661) (16394652523) := rfl
  have hInt4 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-785216661 : Int) * (-785216661 : Int) * (268784631349910265529 : Int) = (616565204711988921 : Int) * 16394652523 * 16394652523 := rfl
  have hBridge8 : (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) = N3.frac (616565204711988921) (268784631349910265529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P02LogY ^ 2) = (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) := pow_two q11EdgeS000G001082P02LogY
  have hBridge10 : (q11EdgeS000G001082P02LogY ^ 2) = N3.frac (616565204711988921) (268784631349910265529) := hBridge9.trans hBridge8
  have hInt11 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (72245178049907164329085763520575285649841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (616565204711988921 : Int) * (616565204711988921 : Int) * (72245178049907164329085763520575285649841 : Int) = (380152651661536805151137991626744241 : Int) * 268784631349910265529 * 268784631349910265529 := rfl
  have hBridge15 : (q11EdgeS000G001082P02LogP1 * (q11EdgeS000G001082P02LogY ^ 2)) = N3.frac (380152651661536805151137991626744241) (72245178049907164329085763520575285649841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (72245178049907164329085763520575285649841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (72245178049907164329085763520575285649841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (380152651661536805151137991626744241 : Int) * 72245178049907164329085763520575285649841 = (380152651661536805151137991626744241 : Int) * 72245178049907164329085763520575285649841 := rfl
  have hBridge19 : (q11EdgeS000G001082P02LogP1 * (q11EdgeS000G001082P02LogY ^ 2)) = q11EdgeS000G001082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P02LogY ^ 2) 1 q11EdgeS000G001082P02LogP1 q11EdgeS000G001082P02LogP2 q11EdgeS000G001082P02LogP1_exact hBridge19
theorem q11EdgeS000G001082P02LogP3_exact : (q11EdgeS000G001082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G001082P02LogP3 := by
  have hBridge1 : q11EdgeS000G001082P02LogP3 = N3.frac (234388897493500855493306093740839835388422830892553961) (19418393548952926183082577799420925712410308450241887626630889) := rfl
  have hBridge2 : q11EdgeS000G001082P02LogP2 = N3.frac (380152651661536805151137991626744241) (72245178049907164329085763520575285649841) := rfl
  have hBridge3 : q11EdgeS000G001082P02LogY = N3.frac (-785216661) (16394652523) := rfl
  have hInt4 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-785216661 : Int) * (-785216661 : Int) * (268784631349910265529 : Int) = (616565204711988921 : Int) * 16394652523 * 16394652523 := rfl
  have hBridge8 : (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) = N3.frac (616565204711988921) (268784631349910265529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P02LogY ^ 2) = (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) := pow_two q11EdgeS000G001082P02LogY
  have hBridge10 : (q11EdgeS000G001082P02LogY ^ 2) = N3.frac (616565204711988921) (268784631349910265529) := hBridge9.trans hBridge8
  have hInt11 : (72245178049907164329085763520575285649841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19418393548952926183082577799420925712410308450241887626630889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (380152651661536805151137991626744241 : Int) * (616565204711988921 : Int) * (19418393548952926183082577799420925712410308450241887626630889 : Int) = (234388897493500855493306093740839835388422830892553961 : Int) * 72245178049907164329085763520575285649841 * 268784631349910265529 := rfl
  have hBridge15 : (q11EdgeS000G001082P02LogP2 * (q11EdgeS000G001082P02LogY ^ 2)) = N3.frac (234388897493500855493306093740839835388422830892553961) (19418393548952926183082577799420925712410308450241887626630889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19418393548952926183082577799420925712410308450241887626630889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19418393548952926183082577799420925712410308450241887626630889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (234388897493500855493306093740839835388422830892553961 : Int) * 19418393548952926183082577799420925712410308450241887626630889 = (234388897493500855493306093740839835388422830892553961 : Int) * 19418393548952926183082577799420925712410308450241887626630889 := rfl
  have hBridge19 : (q11EdgeS000G001082P02LogP2 * (q11EdgeS000G001082P02LogY ^ 2)) = q11EdgeS000G001082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P02LogY ^ 2) 2 q11EdgeS000G001082P02LogP2 q11EdgeS000G001082P02LogP3 q11EdgeS000G001082P02LogP2_exact hBridge19
theorem q11EdgeS000G001082P02LogP4_exact : (q11EdgeS000G001082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G001082P02LogP4 := by
  have hBridge1 : q11EdgeS000G001082P02LogP4 = N3.frac (144516038565297741862182070937019964642854749999545822303928005626666081) (5219365751462787943350828176990106796817793495862922146888380656779552981663325281) := rfl
  have hBridge2 : q11EdgeS000G001082P02LogP3 = N3.frac (234388897493500855493306093740839835388422830892553961) (19418393548952926183082577799420925712410308450241887626630889) := rfl
  have hBridge3 : q11EdgeS000G001082P02LogY = N3.frac (-785216661) (16394652523) := rfl
  have hInt4 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-785216661 : Int) * (-785216661 : Int) * (268784631349910265529 : Int) = (616565204711988921 : Int) * 16394652523 * 16394652523 := rfl
  have hBridge8 : (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) = N3.frac (616565204711988921) (268784631349910265529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P02LogY ^ 2) = (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) := pow_two q11EdgeS000G001082P02LogY
  have hBridge10 : (q11EdgeS000G001082P02LogY ^ 2) = N3.frac (616565204711988921) (268784631349910265529) := hBridge9.trans hBridge8
  have hInt11 : (19418393548952926183082577799420925712410308450241887626630889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5219365751462787943350828176990106796817793495862922146888380656779552981663325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (234388897493500855493306093740839835388422830892553961 : Int) * (616565204711988921 : Int) * (5219365751462787943350828176990106796817793495862922146888380656779552981663325281 : Int) = (144516038565297741862182070937019964642854749999545822303928005626666081 : Int) * 19418393548952926183082577799420925712410308450241887626630889 * 268784631349910265529 := rfl
  have hBridge15 : (q11EdgeS000G001082P02LogP3 * (q11EdgeS000G001082P02LogY ^ 2)) = N3.frac (144516038565297741862182070937019964642854749999545822303928005626666081) (5219365751462787943350828176990106796817793495862922146888380656779552981663325281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5219365751462787943350828176990106796817793495862922146888380656779552981663325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5219365751462787943350828176990106796817793495862922146888380656779552981663325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (144516038565297741862182070937019964642854749999545822303928005626666081 : Int) * 5219365751462787943350828176990106796817793495862922146888380656779552981663325281 = (144516038565297741862182070937019964642854749999545822303928005626666081 : Int) * 5219365751462787943350828176990106796817793495862922146888380656779552981663325281 := rfl
  have hBridge19 : (q11EdgeS000G001082P02LogP3 * (q11EdgeS000G001082P02LogY ^ 2)) = q11EdgeS000G001082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P02LogY ^ 2) 3 q11EdgeS000G001082P02LogP3 q11EdgeS000G001082P02LogP4 q11EdgeS000G001082P02LogP3_exact hBridge19
theorem q11EdgeS000G001082P02LogP5_exact : (q11EdgeS000G001082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G001082P02LogP5 := by
  have hBridge1 : q11EdgeS000G001082P02LogP5 = N3.frac (89103560902178487897296355724617729044088829657363273648070501302749954859457435838488601) (1402885299387272823572114004517196643445925876300297330202405444423597813259887449718294128155808538649) := rfl
  have hBridge2 : q11EdgeS000G001082P02LogP4 = N3.frac (144516038565297741862182070937019964642854749999545822303928005626666081) (5219365751462787943350828176990106796817793495862922146888380656779552981663325281) := rfl
  have hBridge3 : q11EdgeS000G001082P02LogY = N3.frac (-785216661) (16394652523) := rfl
  have hInt4 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-785216661 : Int) * (-785216661 : Int) * (268784631349910265529 : Int) = (616565204711988921 : Int) * 16394652523 * 16394652523 := rfl
  have hBridge8 : (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) = N3.frac (616565204711988921) (268784631349910265529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P02LogY ^ 2) = (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) := pow_two q11EdgeS000G001082P02LogY
  have hBridge10 : (q11EdgeS000G001082P02LogY ^ 2) = N3.frac (616565204711988921) (268784631349910265529) := hBridge9.trans hBridge8
  have hInt11 : (5219365751462787943350828176990106796817793495862922146888380656779552981663325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1402885299387272823572114004517196643445925876300297330202405444423597813259887449718294128155808538649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144516038565297741862182070937019964642854749999545822303928005626666081 : Int) * (616565204711988921 : Int) * (1402885299387272823572114004517196643445925876300297330202405444423597813259887449718294128155808538649 : Int) = (89103560902178487897296355724617729044088829657363273648070501302749954859457435838488601 : Int) * 5219365751462787943350828176990106796817793495862922146888380656779552981663325281 * 268784631349910265529 := rfl
  have hBridge15 : (q11EdgeS000G001082P02LogP4 * (q11EdgeS000G001082P02LogY ^ 2)) = N3.frac (89103560902178487897296355724617729044088829657363273648070501302749954859457435838488601) (1402885299387272823572114004517196643445925876300297330202405444423597813259887449718294128155808538649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1402885299387272823572114004517196643445925876300297330202405444423597813259887449718294128155808538649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1402885299387272823572114004517196643445925876300297330202405444423597813259887449718294128155808538649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89103560902178487897296355724617729044088829657363273648070501302749954859457435838488601 : Int) * 1402885299387272823572114004517196643445925876300297330202405444423597813259887449718294128155808538649 = (89103560902178487897296355724617729044088829657363273648070501302749954859457435838488601 : Int) * 1402885299387272823572114004517196643445925876300297330202405444423597813259887449718294128155808538649 := rfl
  have hBridge19 : (q11EdgeS000G001082P02LogP4 * (q11EdgeS000G001082P02LogY ^ 2)) = q11EdgeS000G001082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P02LogY ^ 2) 4 q11EdgeS000G001082P02LogP4 q11EdgeS000G001082P02LogP5 q11EdgeS000G001082P02LogP4_exact hBridge19
theorem q11EdgeS000G001082P02LogP6_exact : (q11EdgeS000G001082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G001082P02LogP6 := by
  have hBridge1 : q11EdgeS000G001082P02LogP6 = N3.frac (54938155268218851618807906763213089059688104291384604174829289751829741633386199950258441715311833296789521) (377074008022016619595490059293371014563523538069598524018227749644561226302242118465333715801408643199341224361357048930321) := rfl
  have hBridge2 : q11EdgeS000G001082P02LogP5 = N3.frac (89103560902178487897296355724617729044088829657363273648070501302749954859457435838488601) (1402885299387272823572114004517196643445925876300297330202405444423597813259887449718294128155808538649) := rfl
  have hBridge3 : q11EdgeS000G001082P02LogY = N3.frac (-785216661) (16394652523) := rfl
  have hInt4 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-785216661 : Int) * (-785216661 : Int) * (268784631349910265529 : Int) = (616565204711988921 : Int) * 16394652523 * 16394652523 := rfl
  have hBridge8 : (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) = N3.frac (616565204711988921) (268784631349910265529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P02LogY ^ 2) = (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) := pow_two q11EdgeS000G001082P02LogY
  have hBridge10 : (q11EdgeS000G001082P02LogY ^ 2) = N3.frac (616565204711988921) (268784631349910265529) := hBridge9.trans hBridge8
  have hInt11 : (1402885299387272823572114004517196643445925876300297330202405444423597813259887449718294128155808538649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (377074008022016619595490059293371014563523538069598524018227749644561226302242118465333715801408643199341224361357048930321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89103560902178487897296355724617729044088829657363273648070501302749954859457435838488601 : Int) * (616565204711988921 : Int) * (377074008022016619595490059293371014563523538069598524018227749644561226302242118465333715801408643199341224361357048930321 : Int) = (54938155268218851618807906763213089059688104291384604174829289751829741633386199950258441715311833296789521 : Int) * 1402885299387272823572114004517196643445925876300297330202405444423597813259887449718294128155808538649 * 268784631349910265529 := rfl
  have hBridge15 : (q11EdgeS000G001082P02LogP5 * (q11EdgeS000G001082P02LogY ^ 2)) = N3.frac (54938155268218851618807906763213089059688104291384604174829289751829741633386199950258441715311833296789521) (377074008022016619595490059293371014563523538069598524018227749644561226302242118465333715801408643199341224361357048930321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (377074008022016619595490059293371014563523538069598524018227749644561226302242118465333715801408643199341224361357048930321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (377074008022016619595490059293371014563523538069598524018227749644561226302242118465333715801408643199341224361357048930321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54938155268218851618807906763213089059688104291384604174829289751829741633386199950258441715311833296789521 : Int) * 377074008022016619595490059293371014563523538069598524018227749644561226302242118465333715801408643199341224361357048930321 = (54938155268218851618807906763213089059688104291384604174829289751829741633386199950258441715311833296789521 : Int) * 377074008022016619595490059293371014563523538069598524018227749644561226302242118465333715801408643199341224361357048930321 := rfl
  have hBridge19 : (q11EdgeS000G001082P02LogP5 * (q11EdgeS000G001082P02LogY ^ 2)) = q11EdgeS000G001082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P02LogY ^ 2) 5 q11EdgeS000G001082P02LogP5 q11EdgeS000G001082P02LogP6 q11EdgeS000G001082P02LogP5_exact hBridge19
def q11EdgeS000G001082P02LogPositive : QI := ⟨((1418844607737 : Rat) / 1099511627776), ((1418844607739 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G001082P02LogPositive_exact : logPos q11EdgeS000G001082P02LogArgument q11EdgeS000G001082P02LogK = q11EdgeS000G001082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G001082P02LogArgument q11EdgeS000G001082P02LogK q11EdgeS000G001082P02LogDown q11EdgeS000G001082P02LogUp q11EdgeS000G001082P02LogY q11EdgeS000G001082P02LogH0 q11EdgeS000G001082P02LogP6 q11EdgeS000G001082P02LogPositive
    q11EdgeS000G001082P02LogDown_exact q11EdgeS000G001082P02LogUp_exact q11EdgeS000G001082P02LogY_exact q11EdgeS000G001082P02LogH0_exact q11EdgeS000G001082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P02LogDown = N3.frac (7804717931) (8589934592) := rfl
  have hBridge5 : q11EdgeS000G001082P02LogUp = N3.frac (999003895169) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G001082P02LogY = N3.frac (-785216661) (16394652523) := rfl
  have hBridge7 : q11EdgeS000G001082P02LogH0 = N3.frac (540524396452718583680311604381408001927970800213219691404492563425871903534280872201012374415393207396908) (540110840264100037075263891739120707726681462375614472127926096103085158105056668141543239339986287379865) := rfl
  have hBridge8 : q11EdgeS000G001082P02LogP6 = N3.frac (54938155268218851618807906763213089059688104291384604174829289751829741633386199950258441715311833296789521) (377074008022016619595490059293371014563523538069598524018227749644561226302242118465333715801408643199341224361357048930321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (8589934592 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8589934591 rfl
  have hInt11 : (0 : Int) * 8589934592 < (7804717931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7804717930 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G001082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (16394652523 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16394652522 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-785216661 : Int) * 1 < (0 : Int) * 16394652523 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 785216660 rfl
  have hBridge16 : q11EdgeS000G001082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G001082P02LogY) = N3.frac (785216661) (16394652523) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-785216661) (16394652523))
  have hInt18 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (540110840264100037075263891739120707726681462375614472127926096103085158105056668141543239339986287379865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8854929550035477659160368703591574168732783831553697379147416750233985555410921203404725589958899041177706781649395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-785216661 : Int) * (540524396452718583680311604381408001927970800213219691404492563425871903534280872201012374415393207396908 : Int) * (8854929550035477659160368703591574168732783831553697379147416750233985555410921203404725589958899041177706781649395 : Int) = (-424428761771643930650103369431922161752562794248922454144086051052593857106902125505846657458136881314280601484188 : Int) * 16394652523 * 540110840264100037075263891739120707726681462375614472127926096103085158105056668141543239339986287379865 := rfl
  have hBridge22 : (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogH0) = N3.frac (-424428761771643930650103369431922161752562794248922454144086051052593857106902125505846657458136881314280601484188) (8854929550035477659160368703591574168732783831553697379147416750233985555410921203404725589958899041177706781649395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8854929550035477659160368703591574168732783831553697379147416750233985555410921203404725589958899041177706781649395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8854929550035477659160368703591574168732783831553697379147416750233985555410921203404725589958899041177706781649395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-424428761771643930650103369431922161752562794248922454144086051052593857106902125505846657458136881314280601484188 : Int) * (8854929550035477659160368703591574168732783831553697379147416750233985555410921203404725589958899041177706781649395 : Int) = (-848857523543287861300206738863844323505125588497844908288172102105187714213804251011693314916273762628561202968376 : Int) * 1 * 8854929550035477659160368703591574168732783831553697379147416750233985555410921203404725589958899041177706781649395 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogH0)) = N3.frac (-848857523543287861300206738863844323505125588497844908288172102105187714213804251011693314916273762628561202968376) (8854929550035477659160368703591574168732783831553697379147416750233985555410921203404725589958899041177706781649395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (377074008022016619595490059293371014563523538069598524018227749644561226302242118465333715801408643199341224361357048930321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6181997336975877011999132340015484701088940917182629991392513673698818062024027708054548291800529179182086395913831405949321633849883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (785216661 : Int) * (54938155268218851618807906763213089059688104291384604174829289751829741633386199950258441715311833296789521 : Int) * (6181997336975877011999132340015484701088940917182629991392513673698818062024027708054548291800529179182086395913831405949321633849883 : Int) = (43138354841210366085374789349009499422943922953100789956966115143933268365860198048420299690760270315093689699409381 : Int) * 16394652523 * 377074008022016619595490059293371014563523538069598524018227749644561226302242118465333715801408643199341224361357048930321 := rfl
  have hBridge32 : ((-q11EdgeS000G001082P02LogY) * q11EdgeS000G001082P02LogP6) = N3.frac (43138354841210366085374789349009499422943922953100789956966115143933268365860198048420299690760270315093689699409381) (6181997336975877011999132340015484701088940917182629991392513673698818062024027708054548291800529179182086395913831405949321633849883) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (16394652523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-785216661 : Int) * (-785216661 : Int) * (268784631349910265529 : Int) = (616565204711988921 : Int) * 16394652523 * 16394652523 := rfl
  have hBridge37 : (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) = N3.frac (616565204711988921) (268784631349910265529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G001082P02LogY ^ 2) = (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogY) := pow_two q11EdgeS000G001082P02LogY
  have hBridge39 : (q11EdgeS000G001082P02LogY ^ 2) = N3.frac (616565204711988921) (268784631349910265529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 268784631349910265529 - (616565204711988921 : Int) * 1) * (268784631349910265529 : Int) = (268168066145198276608 : Int) * 1 * 268784631349910265529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G001082P02LogY ^ 2)) = N3.frac (268168066145198276608) (268784631349910265529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6181997336975877011999132340015484701088940917182629991392513673698818062024027708054548291800529179182086395913831405949321633849883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (268784631349910265529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6167816450090869572451032520668185087740218337957494059550741063035907071105478591668232012249450786875501818914465450870431983599616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (268168066145198276608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (43138354841210366085374789349009499422943922953100789956966115143933268365860198048420299690760270315093689699409381 : Int) * 268784631349910265529 * (6167816450090869572451032520668185087740218337957494059550741063035907071105478591668232012249450786875501818914465450870431983599616 : Int) = (43138354841210366085374789349009499422943922953100789956966115143933268365860198048420299690760270315093689699409381 : Int) * 6181997336975877011999132340015484701088940917182629991392513673698818062024027708054548291800529179182086395913831405949321633849883 * (268168066145198276608 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G001082P02LogY) * q11EdgeS000G001082P02LogP6) / ((1 : Rat) - (q11EdgeS000G001082P02LogY ^ 2))) = N3.frac (43138354841210366085374789349009499422943922953100789956966115143933268365860198048420299690760270315093689699409381) (6167816450090869572451032520668185087740218337957494059550741063035907071105478591668232012249450786875501818914465450870431983599616) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6167816450090869572451032520668185087740218337957494059550741063035907071105478591668232012249450786875501818914465450870431983599616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3083908225045434786225516260334092543870109168978747029775370531517953535552739295834116006124725393437750909457232725435215991799808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (43138354841210366085374789349009499422943922953100789956966115143933268365860198048420299690760270315093689699409381 : Int) * (3083908225045434786225516260334092543870109168978747029775370531517953535552739295834116006124725393437750909457232725435215991799808 : Int) = (43138354841210366085374789349009499422943922953100789956966115143933268365860198048420299690760270315093689699409381 : Int) * 1 * 6167816450090869572451032520668185087740218337957494059550741063035907071105478591668232012249450786875501818914465450870431983599616 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G001082P02LogY) * q11EdgeS000G001082P02LogP6) / ((1 : Rat) - (q11EdgeS000G001082P02LogY ^ 2)))) = N3.frac (43138354841210366085374789349009499422943922953100789956966115143933268365860198048420299690760270315093689699409381) (3083908225045434786225516260334092543870109168978747029775370531517953535552739295834116006124725393437750909457232725435215991799808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G001082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G001082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G001082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G001082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((999003895169 : Int) * 8589934592 - (7804717931 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := rfl
  have hBridge71 : (q11EdgeS000G001082P02LogUp - q11EdgeS000G001082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (999003895168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (7804717931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 8589934592 * (999003895168 : Int) = (1 : Int) * 1099511627776 * (7804717931 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G001082P02LogUp - q11EdgeS000G001082P02LogDown) / q11EdgeS000G001082P02LogDown) = N3.frac (1) (999003895168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8854929550035477659160368703591574168732783831553697379147416750233985555410921203404725589958899041177706781649395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3083908225045434786225516260334092543870109168978747029775370531517953535552739295834116006124725393437750909457232725435215991799808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1187304666642492392696823760228625629389992030056817606463517654634412111187804628896134662358019276473534100141034599292558156842926080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-848857523543287861300206738863844323505125588497844908288172102105187714213804251011693314916273762628561202968376 : Int) * 3083908225045434786225516260334092543870109168978747029775370531517953535552739295834116006124725393437750909457232725435215991799808 - (43138354841210366085374789349009499422943922953100789956966115143933268365860198048420299690760270315093689699409381 : Int) * 8854929550035477659160368703591574168732783831553697379147416750233985555410921203404725589958899041177706781649395) * (1187304666642492392696823760228625629389992030056817606463517654634412111187804628896134662358019276473534100141034599292558156842926080 : Int) = (-113818240260702827883453048720051105947586880313220665597448012694910694703881561082590092124470346957976333097432878206308278834885989 : Int) * 8854929550035477659160368703591574168732783831553697379147416750233985555410921203404725589958899041177706781649395 * 3083908225045434786225516260334092543870109168978747029775370531517953535552739295834116006124725393437750909457232725435215991799808 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082P02LogY) * q11EdgeS000G001082P02LogP6) / ((1 : Rat) - (q11EdgeS000G001082P02LogY ^ 2))))) = N3.frac (-113818240260702827883453048720051105947586880313220665597448012694910694703881561082590092124470346957976333097432878206308278834885989) (1187304666642492392696823760228625629389992030056817606463517654634412111187804628896134662358019276473534100141034599292558156842926080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G001082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1187304666642492392696823760228625629389992030056817606463517654634412111187804628896134662358019276473534100141034599292558156842926080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (113230196632622946996385932944166720332144930844957123419143453086320124739437544717420068965722968718865785612204990319495979008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-113818240260702827883453048720051105947586880313220665597448012694910694703881561082590092124470346957976333097432878206308278834885989 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1187304666642492392696823760228625629389992030056817606463517654634412111187804628896134662358019276473534100141034599292558156842926080) * (113230196632622946996385932944166720332144930844957123419143453086320124739437544717420068965722968718865785612204990319495979008000000000000000000000 : Int) = (146115829852782809288579540509821721803272219163738915849521966473417104858825775524893699336179546559074834097691119383599247746201135108820697733547 : Int) * 1187304666642492392696823760228625629389992030056817606463517654634412111187804628896134662358019276473534100141034599292558156842926080 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082P02LogY) * q11EdgeS000G001082P02LogP6) / ((1 : Rat) - (q11EdgeS000G001082P02LogY ^ 2))))) + ((q11EdgeS000G001082P02LogK : Rat) * L2.lo)) = N3.frac (146115829852782809288579540509821721803272219163738915849521966473417104858825775524893699336179546559074834097691119383599247746201135108820697733547) (113230196632622946996385932944166720332144930844957123419143453086320124739437544717420068965722968718865785612204990319495979008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8854929550035477659160368703591574168732783831553697379147416750233985555410921203404725589958899041177706781649395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3083908225045434786225516260334092543870109168978747029775370531517953535552739295834116006124725393437750909457232725435215991799808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1187304666642492392696823760228625629389992030056817606463517654634412111187804628896134662358019276473534100141034599292558156842926080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-848857523543287861300206738863844323505125588497844908288172102105187714213804251011693314916273762628561202968376 : Int) * 3083908225045434786225516260334092543870109168978747029775370531517953535552739295834116006124725393437750909457232725435215991799808 + (43138354841210366085374789349009499422943922953100789956966115143933268365860198048420299690760270315093689699409381 : Int) * 8854929550035477659160368703591574168732783831553697379147416750233985555410921203404725589958899041177706781649395) * (1187304666642492392696823760228625629389992030056817606463517654634412111187804628896134662358019276473534100141034599292558156842926080 : Int) = (-113818240260702794666919820988069220208999081575906109930627338807302427839972900253973450412117849674345571212024735584167210289662619 : Int) * 8854929550035477659160368703591574168732783831553697379147416750233985555410921203404725589958899041177706781649395 * 3083908225045434786225516260334092543870109168978747029775370531517953535552739295834116006124725393437750909457232725435215991799808 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P02LogY) * q11EdgeS000G001082P02LogP6) / ((1 : Rat) - (q11EdgeS000G001082P02LogY ^ 2))))) = N3.frac (-113818240260702794666919820988069220208999081575906109930627338807302427839972900253973450412117849674345571212024735584167210289662619) (1187304666642492392696823760228625629389992030056817606463517654634412111187804628896134662358019276473534100141034599292558156842926080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1187304666642492392696823760228625629389992030056817606463517654634412111187804628896134662358019276473534100141034599292558156842926080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (999003895168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1187304666642492392696823760228625629389992030056817606463517654634412111187804628896134662358019276473534100141034599292558156842926080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-113818240260702794666919820988069220208999081575906109930627338807302427839972900253973450412117849674345571212024735584167210289662619 : Int) * 999003895168 + (1 : Int) * 1187304666642492392696823760228625629389992030056817606463517654634412111187804628896134662358019276473534100141034599292558156842926080) * (1187304666642492392696823760228625629389992030056817606463517654634412111187804628896134662358019276473534100141034599292558156842926080 : Int) = (-113818240259514306141113996857261957133960715051035307045641066835073706986687351244341378461809841541197828169336485335684036400188059 : Int) * 1187304666642492392696823760228625629389992030056817606463517654634412111187804628896134662358019276473534100141034599292558156842926080 * 999003895168 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P02LogY) * q11EdgeS000G001082P02LogP6) / ((1 : Rat) - (q11EdgeS000G001082P02LogY ^ 2))))) + ((q11EdgeS000G001082P02LogUp - q11EdgeS000G001082P02LogDown) / q11EdgeS000G001082P02LogDown)) = N3.frac (-113818240259514306141113996857261957133960715051035307045641066835073706986687351244341378461809841541197828169336485335684036400188059) (1187304666642492392696823760228625629389992030056817606463517654634412111187804628896134662358019276473534100141034599292558156842926080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G001082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1187304666642492392696823760228625629389992030056817606463517654634412111187804628896134662358019276473534100141034599292558156842926080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (113230196632622946996385932944166720332144930844957123419143453086320124739437544717420068965722968718865785612204990319495979008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-113818240259514306141113996857261957133960715051035307045641066835073706986687351244341378461809841541197828169336485335684036400188059 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1187304666642492392696823760228625629389992030056817606463517654634412111187804628896134662358019276473534100141034599292558156842926080) * (113230196632622946996385932944166720332144930844957123419143453086320124739437544717420068965722968718865785612204990319495979008000000000000000000000 : Int) = (146115829852896155554821916951402888413896514663792570502173460491967083394489499007742585624349036865411310829259687749036880367487527244305881097813 : Int) * 1187304666642492392696823760228625629389992030056817606463517654634412111187804628896134662358019276473534100141034599292558156842926080 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P02LogY) * q11EdgeS000G001082P02LogP6) / ((1 : Rat) - (q11EdgeS000G001082P02LogY ^ 2))))) + ((q11EdgeS000G001082P02LogUp - q11EdgeS000G001082P02LogDown) / q11EdgeS000G001082P02LogDown)) + ((q11EdgeS000G001082P02LogK : Rat) * L2.hi)) = N3.frac (146115829852896155554821916951402888413896514663792570502173460491967083394489499007742585624349036865411310829259687749036880367487527244305881097813) (113230196632622946996385932944166720332144930844957123419143453086320124739437544717420068965722968718865785612204990319495979008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (113230196632622946996385932944166720332144930844957123419143453086320124739437544717420068965722968718865785612204990319495979008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418844607737 : Int) * 113230196632622946996385932944166720332144930844957123419143453086320124739437544717420068965722968718865785612204990319495979008000000000000000000000 ≤ (146115829852782809288579540509821721803272219163738915849521966473417104858825775524893699336179546559074834097691119383599247746201135108820697733547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76997555764121727973198423486910979416215097766894297863799809592634658763177904166411035635703564850182987221600007920162998902348260732335892201472 rfl
  have hInt115 : (146115829852782809288579540509821721803272219163738915849521966473417104858825775524893699336179546559074834097691119383599247746201135108820697733547 : Int) * 1099511627776 < ((1418844607737 : Int)+1) * 113230196632622946996385932944166720332144930844957123419143453086320124739437544717420068965722968718865785612204990319495979008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36232640868501219023187509457255740915929833078062825555343643493685465976259640551009033330019403868682798390604982399332980105651739267664107798527 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082P02LogY) * q11EdgeS000G001082P02LogP6) / ((1 : Rat) - (q11EdgeS000G001082P02LogY ^ 2))))) + ((q11EdgeS000G001082P02LogK : Rat) * L2.lo))) = N3.frac (1418844607737) 1099511627776 := root129_rdn_cert (1418844607737 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (113230196632622946996385932944166720332144930844957123419143453086320124739437544717420068965722968718865785612204990319495979008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418844607739 : Int)-1) * 113230196632622946996385932944166720332144930844957123419143453086320124739437544717420068965722968718865785612204990319495979008000000000000000000000 < (146115829852896155554821916951402888413896514663792570502173460491967083394489499007742585624349036865411310829259687749036880367487527244305881097813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88392896829985981210275561815324179921295889396537237218870795463796009204075339982953864770253014423022010849666079639145783859906953106281503653887 rfl
  have hInt119 : (146115829852896155554821916951402888413896514663792570502173460491967083394489499007742585624349036865411310829259687749036880367487527244305881097813 : Int) * 1099511627776 ≤ (1418844607739 : Int) * 113230196632622946996385932944166720332144930844957123419143453086320124739437544717420068965722968718865785612204990319495979008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24837299802636965786110371128842540410849041448419886200272657622524115535362204734466204195469954295843774762538910680350195148093046893718496346112 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P02LogY) * q11EdgeS000G001082P02LogP6) / ((1 : Rat) - (q11EdgeS000G001082P02LogY ^ 2))))) + ((q11EdgeS000G001082P02LogUp - q11EdgeS000G001082P02LogDown) / q11EdgeS000G001082P02LogDown)) + ((q11EdgeS000G001082P02LogK : Rat) * L2.hi))) = N3.frac (1418844607739) 1099511627776 := root129_rup_cert (1418844607739 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G001082P02LogPositive.lo = N3.frac (1418844607737) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G001082P02LogPositive.hi = N3.frac (1418844607739) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418844607737 : Int) * 1099511627776 = (1418844607737 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082P02LogY) * q11EdgeS000G001082P02LogP6) / ((1 : Rat) - (q11EdgeS000G001082P02LogY ^ 2))))) + ((q11EdgeS000G001082P02LogK : Rat) * L2.lo))) = q11EdgeS000G001082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418844607739 : Int) * 1099511627776 = (1418844607739 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G001082P02LogY * q11EdgeS000G001082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082P02LogY) * q11EdgeS000G001082P02LogP6) / ((1 : Rat) - (q11EdgeS000G001082P02LogY ^ 2))))) + ((q11EdgeS000G001082P02LogUp - q11EdgeS000G001082P02LogDown) / q11EdgeS000G001082P02LogDown)) + ((q11EdgeS000G001082P02LogK : Rat) * L2.hi))) = q11EdgeS000G001082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G001082P02LogValue : QI := ⟨((1418844607737 : Rat) / 1099511627776), ((1418844607739 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G001082P02LogValue_exact : logI q11EdgeS000G001082P02LogArgument = q11EdgeS000G001082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G001082P02LogArgument q11EdgeS000G001082P02LogK q11EdgeS000G001082P02LogPositive q11EdgeS000G001082P02LogValue q11EdgeS000G001082P02LogK_exact q11EdgeS000G001082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P02LogArgument = N3.frac (5678694718480772876813026389420124957053401) (1562504136309100557352723993072110025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562504136309100557352723993072110025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562504136309100557352723993072110024999999 rfl
  have hInt7 : (0 : Int) * 1562504136309100557352723993072110025000000 < (5678694718480772876813026389420124957053401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5678694718480772876813026389420124957053400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G001082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082P02LogPositive.lo = N3.frac (1418844607737) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G001082P02LogPositive.hi = N3.frac (1418844607739) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G001082P02LogValue.lo = N3.frac (1418844607737) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G001082P02LogValue.hi = N3.frac (1418844607739) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1418844607737 : Int) * 1099511627776 = (1418844607737 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G001082P02LogPositive.lo = q11EdgeS000G001082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1418844607739 : Int) * 1099511627776 = (1418844607739 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G001082P02LogPositive.hi = q11EdgeS000G001082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G001082P02AtanMagnitude : Rat := ((2382998924229441081701 : Rat) / 3293266175000000000)
def q11EdgeS000G001082P02AtanReduced : Rat := ((3293266175000000000 : Rat) / 2382998924229441081701)
def q11EdgeS000G001082P02AtanRatio : Rat := ((3293266175000000000 : Rat) / 2382998924229441081701)
def q11EdgeS000G001082P02AtanDown : Rat := ((379876845 : Rat) / 274877906944)
def q11EdgeS000G001082P02AtanUp : Rat := ((1519507381 : Rat) / 1099511627776)
def q11EdgeS000G001082P02AtanIndex : Nat := 0
theorem q11EdgeS000G001082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G001082P02AtanArgument = q11EdgeS000G001082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G001082P02AtanArgument = N3.frac (2382998924229441081701) (3293266175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt5 : (0 : Int) * 3293266175000000000 ≤ (2382998924229441081701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382998924229441081701 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G001082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G001082P02AtanMagnitude = N3.frac (2382998924229441081701) (3293266175000000000) := rfl
  have hInt8 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2382998924229441081701 : Int) * 3293266175000000000 = (2382998924229441081701 : Int) * 3293266175000000000 := rfl
  have hBridge11 : q11EdgeS000G001082P02AtanArgument = q11EdgeS000G001082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G001082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G001082P02AtanMagnitude = q11EdgeS000G001082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G001082P02AtanMagnitude = N3.frac (2382998924229441081701) (3293266175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt5 : (1 : Int) * 3293266175000000000 < (2382998924229441081701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2379705658054441081700 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G001082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2382998924229441081701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2382998924229441081701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3293266175000000000 * (2382998924229441081701 : Int) = (3293266175000000000 : Int) * 1 * (2382998924229441081701 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G001082P02AtanMagnitude) = N3.frac (3293266175000000000) (2382998924229441081701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G001082P02AtanReduced = N3.frac (3293266175000000000) (2382998924229441081701) := rfl
  have hInt14 : (2382998924229441081701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2382998924229441081701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3293266175000000000 : Int) * 2382998924229441081701 = (3293266175000000000 : Int) * 2382998924229441081701 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G001082P02AtanMagnitude) = q11EdgeS000G001082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G001082P02AtanIndex_exact : atIdx q11EdgeS000G001082P02AtanReduced = q11EdgeS000G001082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G001082P02AtanReduced = N3.frac (3293266175000000000) (2382998924229441081701) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2382998924229441081701 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2382998924229441081700 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3293266175000000000 : Int) * 8 < (1 : Int) * 2382998924229441081701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2356652794829441081700 rfl
  have hBridge13 : q11EdgeS000G001082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G001082P02AtanIndex]
theorem q11EdgeS000G001082P02AtanRatio_exact : (q11EdgeS000G001082P02AtanReduced - (q11EdgeS000G001082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G001082P02AtanReduced * ((q11EdgeS000G001082P02AtanIndex : Rat) / 4)) = q11EdgeS000G001082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G001082P02AtanReduced = N3.frac (3293266175000000000) (2382998924229441081701) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G001082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G001082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G001082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G001082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2382998924229441081701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2382998924229441081701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3293266175000000000 : Int) * 1 - (0 : Int) * 2382998924229441081701) * (2382998924229441081701 : Int) = (3293266175000000000 : Int) * 2382998924229441081701 * 1 := rfl
  have hBridge16 : (q11EdgeS000G001082P02AtanReduced - ((q11EdgeS000G001082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (3293266175000000000) (2382998924229441081701) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2382998924229441081701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3293266175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2382998924229441081701 * 1 := rfl
  have hBridge22 : (q11EdgeS000G001082P02AtanReduced * ((q11EdgeS000G001082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G001082P02AtanReduced * ((q11EdgeS000G001082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2382998924229441081701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2382998924229441081701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3293266175000000000 : Int) * 1 * (2382998924229441081701 : Int) = (3293266175000000000 : Int) * 2382998924229441081701 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082P02AtanReduced - ((q11EdgeS000G001082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082P02AtanReduced * ((q11EdgeS000G001082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3293266175000000000) (2382998924229441081701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G001082P02AtanRatio = N3.frac (3293266175000000000) (2382998924229441081701) := rfl
  have hInt35 : (2382998924229441081701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2382998924229441081701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3293266175000000000 : Int) * 2382998924229441081701 = (3293266175000000000 : Int) * 2382998924229441081701 := rfl
  have hBridge38 : ((q11EdgeS000G001082P02AtanReduced - ((q11EdgeS000G001082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082P02AtanReduced * ((q11EdgeS000G001082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G001082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G001082P02AtanDown_exact : rdn q11EdgeS000G001082P02AtanRatio = q11EdgeS000G001082P02AtanDown := by
  have hBridge1 : q11EdgeS000G001082P02AtanRatio = N3.frac (3293266175000000000) (2382998924229441081701) := rfl
  have hInt2 : 0 < (2382998924229441081701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (1519507380 : Int) * 2382998924229441081701 ≤ (3293266175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 875194739880147546620 rfl
  have hInt4 : (3293266175000000000 : Int) * 1099511627776 < ((1519507380 : Int)+1) * 2382998924229441081701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1507804184349293535080 rfl
  have hBridge5 : (rdn q11EdgeS000G001082P02AtanRatio) = N3.frac (1519507380) 1099511627776 := root129_rdn_cert (1519507380 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082P02AtanDown = N3.frac (379876845) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1519507380 : Int) * 274877906944 = (379876845 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G001082P02AtanRatio) = q11EdgeS000G001082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G001082P02AtanUp_exact : rup q11EdgeS000G001082P02AtanRatio = q11EdgeS000G001082P02AtanUp := by
  have hBridge1 : q11EdgeS000G001082P02AtanRatio = N3.frac (3293266175000000000) (2382998924229441081701) := rfl
  have hInt2 : 0 < (2382998924229441081701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((1519507381 : Int)-1) * 2382998924229441081701 < (3293266175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 875194739880147546619 rfl
  have hInt4 : (3293266175000000000 : Int) * 1099511627776 ≤ (1519507381 : Int) * 2382998924229441081701 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1507804184349293535081 rfl
  have hBridge5 : (rup q11EdgeS000G001082P02AtanRatio) = N3.frac (1519507381) 1099511627776 := root129_rup_cert (1519507381 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082P02AtanUp = N3.frac (1519507381) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1519507381 : Int) * 1099511627776 = (1519507381 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G001082P02AtanRatio) = q11EdgeS000G001082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G001082P02AtanH0 : Rat := ((189622034101796034761894794692849949421904840855928652259146545537259702738850770953118642693140362724617331928416577 : Rat) / (77 * 2 ^ 380))
def q11EdgeS000G001082P02AtanH1 : Rat := ((2509625446995350942367310102352164919397799484611889483273853524203944028306308559193180989877 : Rat) / (231 * 2 ^ 304))
def q11EdgeS000G001082P02AtanH2 : Rat := ((33214608982576625922939961173717470727721558282885419084878238820085237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G001082P02AtanH3 : Rat := ((62798805193839604985643722052660209234587808631 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G001082P02AtanH4 : Rat := ((831135202227301253224271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G001082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082P02AtanP1 : Rat := ((144306417367154025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G001082P02AtanP2 : Rat := ((20824342093343252804558928073700625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G001082P02AtanP3 : Rat := ((3005086201518385380899001149462797916355306113765625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G001082P02AtanP4 : Rat := ((433653223620587648302151398856084232609192766967175691291782125390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G001082P02AtanP5 : Rat := ((62578943080404297467463429699878716507418891204850457012700777999701075900847666015625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G001082P02AtanP6 : Rat := ((9030543078556197911148158060997387668359386885417570739213317581551856097518072759354231255117431640625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G001082P02AtanH6_exact : hsum (-q11EdgeS000G001082P02AtanDown ^ 2) 6 0 = q11EdgeS000G001082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G001082P02AtanDown = N3.frac (379876845) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (379876845 : Int) * (379876845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (144306417367154025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P02AtanDown ^ 2) = (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) := pow_two q11EdgeS000G001082P02AtanDown
  have hBridge8 : (q11EdgeS000G001082P02AtanDown ^ 2) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P02AtanDown ^ 2)) = N3.frac (-144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G001082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G001082P02AtanH5_exact : hsum (-q11EdgeS000G001082P02AtanDown ^ 2) 5 1 = q11EdgeS000G001082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G001082P02AtanDown = N3.frac (379876845) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (379876845 : Int) * (379876845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (144306417367154025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P02AtanDown ^ 2) = (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) := pow_two q11EdgeS000G001082P02AtanDown
  have hBridge8 : (q11EdgeS000G001082P02AtanDown ^ 2) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P02AtanDown ^ 2)) = N3.frac (-144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-144306417367154025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P02AtanDown ^ 2)) * q11EdgeS000G001082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082P02AtanDown ^ 2)) * q11EdgeS000G001082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082P02AtanDown ^ 2)) * q11EdgeS000G001082P02AtanH6)) = q11EdgeS000G001082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P02AtanDown ^ 2) 5 0 q11EdgeS000G001082P02AtanH6 q11EdgeS000G001082P02AtanH5 q11EdgeS000G001082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e5992a16347583ed : q11EdgeS000G001082P02AtanH4 = N3.frac (831135202227301253224271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G001082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P02AtanH4_exact : hsum (-q11EdgeS000G001082P02AtanDown ^ 2) 4 2 = q11EdgeS000G001082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G001082P02AtanDown = N3.frac (379876845) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (379876845 : Int) * (379876845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (144306417367154025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P02AtanDown ^ 2) = (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) := pow_two q11EdgeS000G001082P02AtanDown
  have hBridge8 : (q11EdgeS000G001082P02AtanDown ^ 2) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P02AtanDown ^ 2)) = N3.frac (-144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P02AtanH4 = N3.frac (831135202227301253224271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e5992a16347583ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-144306417367154025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-144306417367154025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P02AtanDown ^ 2)) * q11EdgeS000G001082P02AtanH5) = N3.frac (-144306417367154025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-144306417367154025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831135202227301253224271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082P02AtanDown ^ 2)) * q11EdgeS000G001082P02AtanH5)) = N3.frac (831135202227301253224271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831135202227301253224271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831135202227301253224271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082P02AtanDown ^ 2)) * q11EdgeS000G001082P02AtanH5)) = q11EdgeS000G001082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P02AtanDown ^ 2) 4 1 q11EdgeS000G001082P02AtanH5 q11EdgeS000G001082P02AtanH4 q11EdgeS000G001082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_47c9eea7583257c1 : q11EdgeS000G001082P02AtanH3 = N3.frac (62798805193839604985643722052660209234587808631) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G001082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P02AtanH3_exact : hsum (-q11EdgeS000G001082P02AtanDown ^ 2) 3 3 = q11EdgeS000G001082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G001082P02AtanDown = N3.frac (379876845) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (379876845 : Int) * (379876845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (144306417367154025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P02AtanDown ^ 2) = (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) := pow_two q11EdgeS000G001082P02AtanDown
  have hBridge8 : (q11EdgeS000G001082P02AtanDown ^ 2) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P02AtanDown ^ 2)) = N3.frac (-144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P02AtanH3 = N3.frac (62798805193839604985643722052660209234587808631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_47c9eea7583257c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P02AtanH4 = N3.frac (831135202227301253224271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e5992a16347583ed
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-144306417367154025 : Int) * (831135202227301253224271 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-13326460375682988694371873939538036148975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P02AtanDown ^ 2)) * q11EdgeS000G001082P02AtanH4) = N3.frac (-13326460375682988694371873939538036148975) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-13326460375682988694371873939538036148975 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62798805193839604985643722052660209234587808631 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082P02AtanDown ^ 2)) * q11EdgeS000G001082P02AtanH4)) = N3.frac (62798805193839604985643722052660209234587808631) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62798805193839604985643722052660209234587808631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62798805193839604985643722052660209234587808631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082P02AtanDown ^ 2)) * q11EdgeS000G001082P02AtanH4)) = q11EdgeS000G001082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P02AtanDown ^ 2) 3 2 q11EdgeS000G001082P02AtanH4 q11EdgeS000G001082P02AtanH3 q11EdgeS000G001082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_efdb29ad5a378157 : q11EdgeS000G001082P02AtanH2 = N3.frac (33214608982576625922939961173717470727721558282885419084878238820085237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G001082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P02AtanH2_exact : hsum (-q11EdgeS000G001082P02AtanDown ^ 2) 2 4 = q11EdgeS000G001082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G001082P02AtanDown = N3.frac (379876845) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (379876845 : Int) * (379876845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (144306417367154025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P02AtanDown ^ 2) = (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) := pow_two q11EdgeS000G001082P02AtanDown
  have hBridge8 : (q11EdgeS000G001082P02AtanDown ^ 2) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P02AtanDown ^ 2)) = N3.frac (-144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P02AtanH2 = N3.frac (33214608982576625922939961173717470727721558282885419084878238820085237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_efdb29ad5a378157
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P02AtanH3 = N3.frac (62798805193839604985643722052660209234587808631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_47c9eea7583257c1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-144306417367154025 : Int) * (62798805193839604985643722052660209234587808631 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-9062270592460817960282698142852439880729136913242368281801389775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P02AtanDown ^ 2)) * q11EdgeS000G001082P02AtanH3) = N3.frac (-9062270592460817960282698142852439880729136913242368281801389775) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-9062270592460817960282698142852439880729136913242368281801389775 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33214608982576625922939961173717470727721558282885419084878238820085237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082P02AtanDown ^ 2)) * q11EdgeS000G001082P02AtanH3)) = N3.frac (33214608982576625922939961173717470727721558282885419084878238820085237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33214608982576625922939961173717470727721558282885419084878238820085237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33214608982576625922939961173717470727721558282885419084878238820085237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082P02AtanDown ^ 2)) * q11EdgeS000G001082P02AtanH3)) = q11EdgeS000G001082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P02AtanDown ^ 2) 2 3 q11EdgeS000G001082P02AtanH3 q11EdgeS000G001082P02AtanH2 q11EdgeS000G001082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9d2ae6554af1a94d : q11EdgeS000G001082P02AtanH1 = N3.frac (2509625446995350942367310102352164919397799484611889483273853524203944028306308559193180989877) (((231 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G001082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P02AtanH1_exact : hsum (-q11EdgeS000G001082P02AtanDown ^ 2) 1 5 = q11EdgeS000G001082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G001082P02AtanDown = N3.frac (379876845) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (379876845 : Int) * (379876845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (144306417367154025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P02AtanDown ^ 2) = (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) := pow_two q11EdgeS000G001082P02AtanDown
  have hBridge8 : (q11EdgeS000G001082P02AtanDown ^ 2) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P02AtanDown ^ 2)) = N3.frac (-144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P02AtanH1 = N3.frac (2509625446995350942367310102352164919397799484611889483273853524203944028306308559193180989877) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9d2ae6554af1a94d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P02AtanH2 = N3.frac (33214608982576625922939961173717470727721558282885419084878238820085237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_efdb29ad5a378157
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-144306417367154025 : Int) * (33214608982576625922939961173717470727721558282885419084878238820085237 : Int) * (((77 * 2 ^ 304 : Nat) : Int) : Int) = (-958616245305305138328589396325005869858794847992503290503133551244334040754274921525785 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P02AtanDown ^ 2)) * q11EdgeS000G001082P02AtanH2) = N3.frac (-958616245305305138328589396325005869858794847992503290503133551244334040754274921525785) (((77 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 304 : Nat) : Int) + (-958616245305305138328589396325005869858794847992503290503133551244334040754274921525785 : Int) * 3) * (((231 * 2 ^ 304 : Nat) : Int) : Int) = (2509625446995350942367310102352164919397799484611889483273853524203944028306308559193180989877 : Int) * 3 * ((77 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082P02AtanDown ^ 2)) * q11EdgeS000G001082P02AtanH2)) = N3.frac (2509625446995350942367310102352164919397799484611889483273853524203944028306308559193180989877) (((231 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (2509625446995350942367310102352164919397799484611889483273853524203944028306308559193180989877 : Int) * ((231 * 2 ^ 304 : Nat) : Int) = (2509625446995350942367310102352164919397799484611889483273853524203944028306308559193180989877 : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082P02AtanDown ^ 2)) * q11EdgeS000G001082P02AtanH2)) = q11EdgeS000G001082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P02AtanDown ^ 2) 1 4 q11EdgeS000G001082P02AtanH2 q11EdgeS000G001082P02AtanH1 q11EdgeS000G001082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6d9495713f0bbd53 : q11EdgeS000G001082P02AtanH0 = N3.frac (189622034101796034761894794692849949421904840855928652259146545537259702738850770953118642693140362724617331928416577) (((77 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G001082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P02AtanH0_exact : hsum (-q11EdgeS000G001082P02AtanDown ^ 2) 0 6 = q11EdgeS000G001082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G001082P02AtanDown = N3.frac (379876845) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (379876845 : Int) * (379876845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (144306417367154025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082P02AtanDown ^ 2) = (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) := pow_two q11EdgeS000G001082P02AtanDown
  have hBridge8 : (q11EdgeS000G001082P02AtanDown ^ 2) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082P02AtanDown ^ 2)) = N3.frac (-144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082P02AtanH0 = N3.frac (189622034101796034761894794692849949421904840855928652259146545537259702738850770953118642693140362724617331928416577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6d9495713f0bbd53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082P02AtanH1 = N3.frac (2509625446995350942367310102352164919397799484611889483273853524203944028306308559193180989877) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9d2ae6554af1a94d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-144306417367154025 : Int) * (2509625446995350942367310102352164919397799484611889483273853524203944028306308559193180989877 : Int) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (-120718352396447198085789091192015041404383186309830354616470672833286479555114312513658493293796764565274934975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082P02AtanDown ^ 2)) * q11EdgeS000G001082P02AtanH1) = N3.frac (-120718352396447198085789091192015041404383186309830354616470672833286479555114312513658493293796764565274934975) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 380 : Nat) : Int) + (-120718352396447198085789091192015041404383186309830354616470672833286479555114312513658493293796764565274934975 : Int) * 1) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (189622034101796034761894794692849949421904840855928652259146545537259702738850770953118642693140362724617331928416577 : Int) * 1 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082P02AtanDown ^ 2)) * q11EdgeS000G001082P02AtanH1)) = N3.frac (189622034101796034761894794692849949421904840855928652259146545537259702738850770953118642693140362724617331928416577) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (189622034101796034761894794692849949421904840855928652259146545537259702738850770953118642693140362724617331928416577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) = (189622034101796034761894794692849949421904840855928652259146545537259702738850770953118642693140362724617331928416577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082P02AtanDown ^ 2)) * q11EdgeS000G001082P02AtanH1)) = q11EdgeS000G001082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082P02AtanDown ^ 2) 0 5 q11EdgeS000G001082P02AtanH1 q11EdgeS000G001082P02AtanH0 q11EdgeS000G001082P02AtanH1_exact hBridge33
theorem q11EdgeS000G001082P02AtanP0_exact : (q11EdgeS000G001082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G001082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G001082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4bbdf43b954764ba : q11EdgeS000G001082P02AtanP1 = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G001082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P02AtanP1_exact : (q11EdgeS000G001082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G001082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G001082P02AtanP1 = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4bbdf43b954764ba
  have hBridge2 : q11EdgeS000G001082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082P02AtanDown = N3.frac (379876845) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (379876845 : Int) * (379876845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (144306417367154025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P02AtanDown ^ 2) = (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) := pow_two q11EdgeS000G001082P02AtanDown
  have hBridge10 : (q11EdgeS000G001082P02AtanDown ^ 2) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (144306417367154025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (144306417367154025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P02AtanP0 * (q11EdgeS000G001082P02AtanDown ^ 2)) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (144306417367154025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (144306417367154025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P02AtanP0 * (q11EdgeS000G001082P02AtanDown ^ 2)) = q11EdgeS000G001082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P02AtanDown ^ 2) 0 q11EdgeS000G001082P02AtanP0 q11EdgeS000G001082P02AtanP1 q11EdgeS000G001082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ca6f99a98da89dd2 : q11EdgeS000G001082P02AtanP2 = N3.frac (20824342093343252804558928073700625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G001082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P02AtanP2_exact : (q11EdgeS000G001082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G001082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G001082P02AtanP2 = N3.frac (20824342093343252804558928073700625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ca6f99a98da89dd2
  have hBridge2 : q11EdgeS000G001082P02AtanP1 = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4bbdf43b954764ba
  have hBridge3 : q11EdgeS000G001082P02AtanDown = N3.frac (379876845) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (379876845 : Int) * (379876845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (144306417367154025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P02AtanDown ^ 2) = (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) := pow_two q11EdgeS000G001082P02AtanDown
  have hBridge10 : (q11EdgeS000G001082P02AtanDown ^ 2) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (144306417367154025 : Int) * (144306417367154025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (20824342093343252804558928073700625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P02AtanP1 * (q11EdgeS000G001082P02AtanDown ^ 2)) = N3.frac (20824342093343252804558928073700625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20824342093343252804558928073700625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (20824342093343252804558928073700625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P02AtanP1 * (q11EdgeS000G001082P02AtanDown ^ 2)) = q11EdgeS000G001082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P02AtanDown ^ 2) 1 q11EdgeS000G001082P02AtanP1 q11EdgeS000G001082P02AtanP2 q11EdgeS000G001082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8b458d4e6ecefe23 : q11EdgeS000G001082P02AtanP3 = N3.frac (3005086201518385380899001149462797916355306113765625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G001082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P02AtanP3_exact : (q11EdgeS000G001082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G001082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G001082P02AtanP3 = N3.frac (3005086201518385380899001149462797916355306113765625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8b458d4e6ecefe23
  have hBridge2 : q11EdgeS000G001082P02AtanP2 = N3.frac (20824342093343252804558928073700625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ca6f99a98da89dd2
  have hBridge3 : q11EdgeS000G001082P02AtanDown = N3.frac (379876845) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (379876845 : Int) * (379876845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (144306417367154025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P02AtanDown ^ 2) = (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) := pow_two q11EdgeS000G001082P02AtanDown
  have hBridge10 : (q11EdgeS000G001082P02AtanDown ^ 2) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20824342093343252804558928073700625 : Int) * (144306417367154025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (3005086201518385380899001149462797916355306113765625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P02AtanP2 * (q11EdgeS000G001082P02AtanDown ^ 2)) = N3.frac (3005086201518385380899001149462797916355306113765625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3005086201518385380899001149462797916355306113765625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (3005086201518385380899001149462797916355306113765625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P02AtanP2 * (q11EdgeS000G001082P02AtanDown ^ 2)) = q11EdgeS000G001082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P02AtanDown ^ 2) 2 q11EdgeS000G001082P02AtanP2 q11EdgeS000G001082P02AtanP3 q11EdgeS000G001082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2a4bc48c41104946 : q11EdgeS000G001082P02AtanP4 = N3.frac (433653223620587648302151398856084232609192766967175691291782125390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G001082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P02AtanP4_exact : (q11EdgeS000G001082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G001082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G001082P02AtanP4 = N3.frac (433653223620587648302151398856084232609192766967175691291782125390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2a4bc48c41104946
  have hBridge2 : q11EdgeS000G001082P02AtanP3 = N3.frac (3005086201518385380899001149462797916355306113765625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8b458d4e6ecefe23
  have hBridge3 : q11EdgeS000G001082P02AtanDown = N3.frac (379876845) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (379876845 : Int) * (379876845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (144306417367154025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P02AtanDown ^ 2) = (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) := pow_two q11EdgeS000G001082P02AtanDown
  have hBridge10 : (q11EdgeS000G001082P02AtanDown ^ 2) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3005086201518385380899001149462797916355306113765625 : Int) * (144306417367154025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (433653223620587648302151398856084232609192766967175691291782125390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P02AtanP3 * (q11EdgeS000G001082P02AtanDown ^ 2)) = N3.frac (433653223620587648302151398856084232609192766967175691291782125390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (433653223620587648302151398856084232609192766967175691291782125390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (433653223620587648302151398856084232609192766967175691291782125390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P02AtanP3 * (q11EdgeS000G001082P02AtanDown ^ 2)) = q11EdgeS000G001082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P02AtanDown ^ 2) 3 q11EdgeS000G001082P02AtanP3 q11EdgeS000G001082P02AtanP4 q11EdgeS000G001082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4e07ee5ec005e8ec : q11EdgeS000G001082P02AtanP5 = N3.frac (62578943080404297467463429699878716507418891204850457012700777999701075900847666015625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G001082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P02AtanP5_exact : (q11EdgeS000G001082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G001082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G001082P02AtanP5 = N3.frac (62578943080404297467463429699878716507418891204850457012700777999701075900847666015625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4e07ee5ec005e8ec
  have hBridge2 : q11EdgeS000G001082P02AtanP4 = N3.frac (433653223620587648302151398856084232609192766967175691291782125390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2a4bc48c41104946
  have hBridge3 : q11EdgeS000G001082P02AtanDown = N3.frac (379876845) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (379876845 : Int) * (379876845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (144306417367154025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P02AtanDown ^ 2) = (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) := pow_two q11EdgeS000G001082P02AtanDown
  have hBridge10 : (q11EdgeS000G001082P02AtanDown ^ 2) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (433653223620587648302151398856084232609192766967175691291782125390625 : Int) * (144306417367154025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (62578943080404297467463429699878716507418891204850457012700777999701075900847666015625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P02AtanP4 * (q11EdgeS000G001082P02AtanDown ^ 2)) = N3.frac (62578943080404297467463429699878716507418891204850457012700777999701075900847666015625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62578943080404297467463429699878716507418891204850457012700777999701075900847666015625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (62578943080404297467463429699878716507418891204850457012700777999701075900847666015625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P02AtanP4 * (q11EdgeS000G001082P02AtanDown ^ 2)) = q11EdgeS000G001082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P02AtanDown ^ 2) 4 q11EdgeS000G001082P02AtanP4 q11EdgeS000G001082P02AtanP5 q11EdgeS000G001082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2cabb1e8231aa6d4 : q11EdgeS000G001082P02AtanP6 = N3.frac (9030543078556197911148158060997387668359386885417570739213317581551856097518072759354231255117431640625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G001082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P02AtanP6_exact : (q11EdgeS000G001082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G001082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G001082P02AtanP6 = N3.frac (9030543078556197911148158060997387668359386885417570739213317581551856097518072759354231255117431640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_2cabb1e8231aa6d4
  have hBridge2 : q11EdgeS000G001082P02AtanP5 = N3.frac (62578943080404297467463429699878716507418891204850457012700777999701075900847666015625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4e07ee5ec005e8ec
  have hBridge3 : q11EdgeS000G001082P02AtanDown = N3.frac (379876845) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (379876845 : Int) * (379876845 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (144306417367154025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082P02AtanDown ^ 2) = (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanDown) := pow_two q11EdgeS000G001082P02AtanDown
  have hBridge10 : (q11EdgeS000G001082P02AtanDown ^ 2) = N3.frac (144306417367154025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62578943080404297467463429699878716507418891204850457012700777999701075900847666015625 : Int) * (144306417367154025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (9030543078556197911148158060997387668359386885417570739213317581551856097518072759354231255117431640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082P02AtanP5 * (q11EdgeS000G001082P02AtanDown ^ 2)) = N3.frac (9030543078556197911148158060997387668359386885417570739213317581551856097518072759354231255117431640625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9030543078556197911148158060997387668359386885417570739213317581551856097518072759354231255117431640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (9030543078556197911148158060997387668359386885417570739213317581551856097518072759354231255117431640625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082P02AtanP5 * (q11EdgeS000G001082P02AtanDown ^ 2)) = q11EdgeS000G001082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082P02AtanDown ^ 2) 5 q11EdgeS000G001082P02AtanP5 q11EdgeS000G001082P02AtanP6 q11EdgeS000G001082P02AtanP5_exact hBridge19
def q11EdgeS000G001082P02AtanSeries : QI := ⟨((70754594472098566218811202713067129341015795318430644206640507753986752047714239246068351889937471635151710376895360258989408720438638596572076300295 : Rat) / (1001 * 2 ^ 494)), ((70754594518662762252084962549219010297849026658313729460825954180902937995556327889452781566314196296972451366733433229978404559110204881452665153529 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS000G001082P02AtanShifted : QI := ⟨((70754594472098566218811202713067129341015795318430644206640507753986752047714239246068351889937471635151710376895360258989408720438638596572076300295 : Rat) / (1001 * 2 ^ 494)), ((70754594518662762252084962549219010297849026658313729460825954180902937995556327889452781566314196296972451366733433229978404559110204881452665153529 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS000G001082P02AtanPositive : QI := ⟨((7662837920996587162032514200823579689517170950523459978833153662373131218235354102378568234247892718498292485874306448843742554368809976975535486941337119255954994007 : Rat) / (95462799072265625 * 2 ^ 494)), ((7662837921001027869839031147112573510721853153515861476216736495799976552961964534899818710414936026705010594283116329721302161975538975394631792990593343280596372649 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G001082P02AtanValue : QI := ⟨((1725589319765 : Rat) / 1099511627776), ((1725589319767 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f8be3bb26494e061 : q11EdgeS000G001082P02AtanSeries.lo = N3.frac (70754594472098566218811202713067129341015795318430644206640507753986752047714239246068351889937471635151710376895360258989408720438638596572076300295) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G001082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3932bdc09611e015 : q11EdgeS000G001082P02AtanSeries.hi = N3.frac (70754594518662762252084962549219010297849026658313729460825954180902937995556327889452781566314196296972451366733433229978404559110204881452665153529) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G001082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P02AtanSeries_exact : atser q11EdgeS000G001082P02AtanRatio = q11EdgeS000G001082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G001082P02AtanRatio q11EdgeS000G001082P02AtanDown q11EdgeS000G001082P02AtanUp q11EdgeS000G001082P02AtanH0 q11EdgeS000G001082P02AtanP6 q11EdgeS000G001082P02AtanSeries
    q11EdgeS000G001082P02AtanDown_exact q11EdgeS000G001082P02AtanUp_exact q11EdgeS000G001082P02AtanH0_exact q11EdgeS000G001082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P02AtanDown = N3.frac (379876845) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G001082P02AtanUp = N3.frac (1519507381) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G001082P02AtanH0 = N3.frac (189622034101796034761894794692849949421904840855928652259146545537259702738850770953118642693140362724617331928416577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6d9495713f0bbd53
  have hBridge7 : q11EdgeS000G001082P02AtanP6 = N3.frac (9030543078556197911148158060997387668359386885417570739213317581551856097518072759354231255117431640625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_2cabb1e8231aa6d4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (379876845 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 379876845 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G001082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (379876845 : Int) * (189622034101796034761894794692849949421904840855928652259146545537259702738850770953118642693140362724617331928416577 : Int) * (((77 * 2 ^ 418 : Nat) : Int) : Int) = (72033020057072686518858920829842582844802784834577275965306712111343045822072489795488352896952464133983235885284655116459565 : Int) * 274877906944 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanH0) = N3.frac (72033020057072686518858920829842582844802784834577275965306712111343045822072489795488352896952464133983235885284655116459565) (((77 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (379876845 : Int) * (9030543078556197911148158060997387668359386885417570739213317581551856097518072759354231255117431640625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (3430494213318515617682552611773005180698270216166803279976672864862949298219177810303929606594400036143798828125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanP6) = N3.frac (3430494213318515617682552611773005180698270216166803279976672864862949298219177810303929606594400036143798828125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3430494213318515617682552611773005180698270216166803279976672864862949298219177810303929606594400036143798828125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (3430494213318515617682552611773005180698270216166803279976672864862949298219177810303929606594400036143798828125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanP6) / (13 : Rat)) = N3.frac (3430494213318515617682552611773005180698270216166803279976672864862949298219177810303929606594400036143798828125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((72033020057072686518858920829842582844802784834577275965306712111343045822072489795488352896952464133983235885284655116459565 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (3430494213318515617682552611773005180698270216166803279976672864862949298219177810303929606594400036143798828125 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (70754594472098566218811202713067129341015795318430644206640507753986752047714239246068351889937471635151710376895360258989408720438638596572076300295 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanH0) - ((q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanP6) / (13 : Rat))) = N3.frac (70754594472098566218811202713067129341015795318430644206640507753986752047714239246068351889937471635151710376895360258989408720438638596572076300295) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((72033020057072686518858920829842582844802784834577275965306712111343045822072489795488352896952464133983235885284655116459565 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (3430494213318515617682552611773005180698270216166803279976672864862949298219177810303929606594400036143798828125 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (70754594472098566218811202713067129869311904169482049329753609967029549875247852535756057006345092824045902302648743045794568135976244162717095831545 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanH0) + ((q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanP6) / (13 : Rat))) = N3.frac (70754594472098566218811202713067129869311904169482049329753609967029549875247852535756057006345092824045902302648743045794568135976244162717095831545) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1519507381 : Int) * 274877906944 - (379876845 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G001082P02AtanUp - q11EdgeS000G001082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((70754594472098566218811202713067129869311904169482049329753609967029549875247852535756057006345092824045902302648743045794568135976244162717095831545 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 494 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (70754594518662762252084962549219010297849026658313729460825954180902937995556327889452781566314196296972451366733433229978404559110204881452665153529 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanH0) + ((q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G001082P02AtanUp - q11EdgeS000G001082P02AtanDown)) = N3.frac (70754594518662762252084962549219010297849026658313729460825954180902937995556327889452781566314196296972451366733433229978404559110204881452665153529) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G001082P02AtanSeries.lo = N3.frac (70754594472098566218811202713067129341015795318430644206640507753986752047714239246068351889937471635151710376895360258989408720438638596572076300295) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f8be3bb26494e061
  have hBridge52 : q11EdgeS000G001082P02AtanSeries.hi = N3.frac (70754594518662762252084962549219010297849026658313729460825954180902937995556327889452781566314196296972451366733433229978404559110204881452665153529) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3932bdc09611e015
  have hInt53 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (70754594472098566218811202713067129341015795318430644206640507753986752047714239246068351889937471635151710376895360258989408720438638596572076300295 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (70754594472098566218811202713067129341015795318430644206640507753986752047714239246068351889937471635151710376895360258989408720438638596572076300295 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanH0) - ((q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanP6) / (13 : Rat))) = q11EdgeS000G001082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (70754594518662762252084962549219010297849026658313729460825954180902937995556327889452781566314196296972451366733433229978404559110204881452665153529 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (70754594518662762252084962549219010297849026658313729460825954180902937995556327889452781566314196296972451366733433229978404559110204881452665153529 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanH0) + ((q11EdgeS000G001082P02AtanDown * q11EdgeS000G001082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G001082P02AtanUp - q11EdgeS000G001082P02AtanDown)) = q11EdgeS000G001082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_02bd1a52e4c9fa3e : q11EdgeS000G001082P02AtanShifted.lo = N3.frac (70754594472098566218811202713067129341015795318430644206640507753986752047714239246068351889937471635151710376895360258989408720438638596572076300295) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G001082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_68130d6919fcb626 : q11EdgeS000G001082P02AtanShifted.hi = N3.frac (70754594518662762252084962549219010297849026658313729460825954180902937995556327889452781566314196296972451366733433229978404559110204881452665153529) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G001082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P02AtanShifted_exact : atanS q11EdgeS000G001082P02AtanReduced = q11EdgeS000G001082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G001082P02AtanReduced q11EdgeS000G001082P02AtanRatio q11EdgeS000G001082P02AtanIndex q11EdgeS000G001082P02AtanSeries q11EdgeS000G001082P02AtanShifted
    q11EdgeS000G001082P02AtanIndex_exact q11EdgeS000G001082P02AtanRatio_exact q11EdgeS000G001082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P02AtanSeries.lo = N3.frac (70754594472098566218811202713067129341015795318430644206640507753986752047714239246068351889937471635151710376895360258989408720438638596572076300295) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f8be3bb26494e061
  have hBridge5 : q11EdgeS000G001082P02AtanSeries.hi = N3.frac (70754594518662762252084962549219010297849026658313729460825954180902937995556327889452781566314196296972451366733433229978404559110204881452665153529) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3932bdc09611e015
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (70754594472098566218811202713067129341015795318430644206640507753986752047714239246068351889937471635151710376895360258989408720438638596572076300295 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (70754594472098566218811202713067129341015795318430644206640507753986752047714239246068351889937471635151710376895360258989408720438638596572076300295 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G001082P02AtanSeries.lo) = N3.frac (70754594472098566218811202713067129341015795318430644206640507753986752047714239246068351889937471635151710376895360258989408720438638596572076300295) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (70754594518662762252084962549219010297849026658313729460825954180902937995556327889452781566314196296972451366733433229978404559110204881452665153529 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (70754594518662762252084962549219010297849026658313729460825954180902937995556327889452781566314196296972451366733433229978404559110204881452665153529 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G001082P02AtanSeries.hi) = N3.frac (70754594518662762252084962549219010297849026658313729460825954180902937995556327889452781566314196296972451366733433229978404559110204881452665153529) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G001082P02AtanShifted.lo = N3.frac (70754594472098566218811202713067129341015795318430644206640507753986752047714239246068351889937471635151710376895360258989408720438638596572076300295) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_02bd1a52e4c9fa3e
  have hBridge17 : q11EdgeS000G001082P02AtanShifted.hi = N3.frac (70754594518662762252084962549219010297849026658313729460825954180902937995556327889452781566314196296972451366733433229978404559110204881452665153529) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_68130d6919fcb626
  have hInt18 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (70754594472098566218811202713067129341015795318430644206640507753986752047714239246068351889937471635151710376895360258989408720438638596572076300295 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (70754594472098566218811202713067129341015795318430644206640507753986752047714239246068351889937471635151710376895360258989408720438638596572076300295 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G001082P02AtanSeries.lo) = q11EdgeS000G001082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (70754594518662762252084962549219010297849026658313729460825954180902937995556327889452781566314196296972451366733433229978404559110204881452665153529 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (70754594518662762252084962549219010297849026658313729460825954180902937995556327889452781566314196296972451366733433229978404559110204881452665153529 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G001082P02AtanSeries.hi) = q11EdgeS000G001082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G001082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_eb59afcd15332976 : q11EdgeS000G001082P02AtanPositive.lo = N3.frac (7662837920996587162032514200823579689517170950523459978833153662373131218235354102378568234247892718498292485874306448843742554368809976975535486941337119255954994007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G001082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_688ef22f390d9f60 : q11EdgeS000G001082P02AtanPositive.hi = N3.frac (7662837921001027869839031147112573510721853153515861476216736495799976552961964534899818710414936026705010594283116329721302161975538975394631792990593343280596372649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G001082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082P02AtanPositive_exact : atanP q11EdgeS000G001082P02AtanMagnitude = q11EdgeS000G001082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G001082P02AtanMagnitude q11EdgeS000G001082P02AtanReduced q11EdgeS000G001082P02AtanShifted q11EdgeS000G001082P02AtanPositive
    q11EdgeS000G001082P02AtanReduced_exact q11EdgeS000G001082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P02AtanMagnitude = N3.frac (2382998924229441081701) (3293266175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt7 : (1 : Int) * 3293266175000000000 < (2382998924229441081701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2379705658054441081700 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G001082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G001082P02AtanShifted.lo = N3.frac (70754594472098566218811202713067129341015795318430644206640507753986752047714239246068351889937471635151710376895360258989408720438638596572076300295) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_02bd1a52e4c9fa3e
  have hBridge24 : q11EdgeS000G001082P02AtanShifted.hi = N3.frac (70754594518662762252084962549219010297849026658313729460825954180902937995556327889452781566314196296972451366733433229978404559110204881452665153529) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_68130d6919fcb626
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (70754594518662762252084962549219010297849026658313729460825954180902937995556327889452781566314196296972451366733433229978404559110204881452665153529 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7662837920996587162032514200823579689517170950523459978833153662373131218235354102378568234247892718498292485874306448843742554368809976975535486941337119255954994007 : Int) * 100000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082P02AtanShifted.hi) = N3.frac (7662837920996587162032514200823579689517170950523459978833153662373131218235354102378568234247892718498292485874306448843742554368809976975535486941337119255954994007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (70754594472098566218811202713067129341015795318430644206640507753986752047714239246068351889937471635151710376895360258989408720438638596572076300295 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7662837921001027869839031147112573510721853153515861476216736495799976552961964534899818710414936026705010594283116329721302161975538975394631792990593343280596372649 : Int) * 200000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082P02AtanShifted.lo) = N3.frac (7662837921001027869839031147112573510721853153515861476216736495799976552961964534899818710414936026705010594283116329721302161975538975394631792990593343280596372649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G001082P02AtanPositive.lo = N3.frac (7662837920996587162032514200823579689517170950523459978833153662373131218235354102378568234247892718498292485874306448843742554368809976975535486941337119255954994007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_eb59afcd15332976
  have hBridge46 : q11EdgeS000G001082P02AtanPositive.hi = N3.frac (7662837921001027869839031147112573510721853153515861476216736495799976552961964534899818710414936026705010594283116329721302161975538975394631792990593343280596372649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_688ef22f390d9f60
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7662837920996587162032514200823579689517170950523459978833153662373131218235354102378568234247892718498292485874306448843742554368809976975535486941337119255954994007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7662837920996587162032514200823579689517170950523459978833153662373131218235354102378568234247892718498292485874306448843742554368809976975535486941337119255954994007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082P02AtanShifted.hi) = q11EdgeS000G001082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7662837921001027869839031147112573510721853153515861476216736495799976552961964534899818710414936026705010594283116329721302161975538975394631792990593343280596372649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7662837921001027869839031147112573510721853153515861476216736495799976552961964534899818710414936026705010594283116329721302161975538975394631792990593343280596372649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082P02AtanShifted.lo) = q11EdgeS000G001082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G001082P02AtanValue_exact : atanI q11EdgeS000G001082P02AtanArgument = q11EdgeS000G001082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G001082P02AtanArgument q11EdgeS000G001082P02AtanMagnitude q11EdgeS000G001082P02AtanPositive q11EdgeS000G001082P02AtanValue
    q11EdgeS000G001082P02AtanMagnitude_exact q11EdgeS000G001082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P02AtanArgument = N3.frac (2382998924229441081701) (3293266175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt7 : (0 : Int) * 3293266175000000000 ≤ (2382998924229441081701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382998924229441081701 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G001082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082P02AtanPositive.lo = N3.frac (7662837920996587162032514200823579689517170950523459978833153662373131218235354102378568234247892718498292485874306448843742554368809976975535486941337119255954994007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_eb59afcd15332976
  have hBridge10 : q11EdgeS000G001082P02AtanPositive.hi = N3.frac (7662837921001027869839031147112573510721853153515861476216736495799976552961964534899818710414936026705010594283116329721302161975538975394631792990593343280596372649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_688ef22f390d9f60
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1725589319765 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7662837920996587162032514200823579689517170950523459978833153662373131218235354102378568234247892718498292485874306448843742554368809976975535486941337119255954994007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 859335133993883666781996381427753466114417951015264783617274452246310002249321591127215557087853481013672298309216190873085876750848343276006839085709442032894738432 rfl
  have hInt13 : (7662837920996587162032514200823579689517170950523459978833153662373131218235354102378568234247892718498292485874306448843742554368809976975535486941337119255954994007 : Int) * 1099511627776 < ((1725589319765 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4023274707984722932613283035795620708970498831496666657023375729917747982998468074092200707234889430128494511147858855249325722710038490460862639314290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G001082P02AtanPositive.lo) = N3.frac (1725589319765) 1099511627776 := root129_rdn_cert (1725589319765 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1725589319767 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7662837921001027869839031147112573510721853153515861476216736495799976552961964534899818710414936026705010594283116329721302161975538975394631792990593343280596372649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 859335160836315142527075830170813575982529716066299583057602471929268621465050687348680384221797445217690871450360654893106979972671616665523872118469607343075098623 rfl
  have hInt17 : (7662837921001027869839031147112573510721853153515861476216736495799976552961964534899818710414936026705010594283116329721302161975538975394631792990593343280596372649 : Int) * 1099511627776 ≤ (1725589319767 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4023274681142291456868203587052560599102387066445631857583047710234789363782738977870735880100945465924475938006714391229304619488215217071345606281530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G001082P02AtanPositive.hi) = N3.frac (1725589319767) 1099511627776 := root129_rup_cert (1725589319767 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G001082P02AtanValue.lo = N3.frac (1725589319765) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G001082P02AtanValue.hi = N3.frac (1725589319767) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1725589319765 : Int) * 1099511627776 = (1725589319765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G001082P02AtanPositive.lo) = q11EdgeS000G001082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1725589319767 : Int) * 1099511627776 = (1725589319767 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G001082P02AtanPositive.hi) = q11EdgeS000G001082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G001082P02 : EV := ⟨⟨((-739118713119 : Rat) / 1099511627776), ((-184779678279 : Rat) / 274877906944)⟩, ⟨((1418844607737 : Rat) / 2199023255552), ((1418844607739 : Rat) / 2199023255552)⟩, ⟨((1725589319765 : Rat) / 1099511627776), ((1725589319767 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G001082P02AtU_exact : edge q11EdgeS000G001082P02U q11EdgeS000G001082Y = q11EdgeS000G001082P02 := by
  refine q11Edge082_exact q11EdgeS000G001082P02U q11EdgeS000G001082Y q11EdgeS000G001082P02LogArgument q11EdgeS000G001082P02AtanArgument q11EdgeS000G001082P02LogValue q11EdgeS000G001082P02AtanValue q11EdgeS000G001082P02
    q11EdgeS000G001082P02LogArgument_exact q11EdgeS000G001082P02AtanArgument_exact q11EdgeS000G001082P02LogValue_exact q11EdgeS000G001082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082P02U = N3.frac (2382998924229441081701) (1250001654522545245000) := rfl
  have hBridge5 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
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
  have hInt17 : 0 < (1250001654522545245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250001654522545244999 rfl
  have hInt18 : (0 : Int) * 1250001654522545245000 ≤ (2382998924229441081701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382998924229441081701 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G001082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000330904509049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000330904509048 rfl
  have hInt22 : (0 : Int) * 250000330904509049 ≤ (658653235000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658653235000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G001082P02LogValue.lo = N3.frac (1418844607737) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G001082P02LogValue.hi = N3.frac (1418844607739) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1418844607737 : Int) * (2199023255552 : Int) = (1418844607737 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P02LogValue.lo) = N3.frac (1418844607737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1418844607739 : Int) * (2199023255552 : Int) = (1418844607739 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P02LogValue.hi) = N3.frac (1418844607739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G001082P02AtanValue.lo = N3.frac (1725589319765) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G001082P02AtanValue.hi = N3.frac (1725589319767) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1418844607737 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780178647815 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P02LogValue.lo) - (1 : Rat)) = N3.frac (-780178647815) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (549756541554710765768223490048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2382998924229441081701 : Int) * (-780178647815 : Int) * (549756541554710765768223490048000 : Int) = (-371832975689984996786939424026663 : Int) * 1250001654522545245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P02LogValue.lo) - (1 : Rat))) = N3.frac (-371832975689984996786939424026663) (549756541554710765768223490048000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (658653235000000 : Int) * (1725589319765 : Int) * (4294972980896177857564246016 : Int) = (17758827933510417027734375 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G001082Y * q11EdgeS000G001082P02AtanValue.lo) = N3.frac (17758827933510417027734375) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (549756541554710765768223490048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (549756541554710765768223490048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-371832975689984996786939424026663 : Int) * 4294972980896177857564246016 + (17758827933510417027734375 : Int) * 549756541554710765768223490048000) * (549756541554710765768223490048000 : Int) = (-369559845714495663407389424026663 : Int) * 549756541554710765768223490048000 * 4294972980896177857564246016 := rfl
  have hBridge57 : ((q11EdgeS000G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P02AtanValue.lo)) = N3.frac (-369559845714495663407389424026663) (549756541554710765768223490048000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1418844607739 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780178647813 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P02LogValue.hi) - (1 : Rat)) = N3.frac (-780178647813) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2382998924229441081701 : Int) * (-780178647813 : Int) * (2748782707773553828841117450240000 : Int) = (-1859164878445158986086238237969913 : Int) * 1250001654522545245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1859164878445158986086238237969913) (2748782707773553828841117450240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (658653235000000 : Int) * (1725589319767 : Int) * (4294972980896177857564246016 : Int) = (17758827933530999941328125 : Int) * 250000330904509049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G001082Y * q11EdgeS000G001082P02AtanValue.hi) = N3.frac (17758827933530999941328125) (4294972980896177857564246016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294972980896177857564246016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1859164878445158986086238237969913 : Int) * 4294972980896177857564246016 + (17758827933530999941328125 : Int) * 2748782707773553828841117450240000) * (2748782707773553828841117450240000 : Int) = (-1847799228567699146123788237969913 : Int) * 2748782707773553828841117450240000 * 4294972980896177857564246016 := rfl
  have hBridge77 : ((q11EdgeS000G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P02AtanValue.hi)) = N3.frac (-1847799228567699146123788237969913) (2748782707773553828841117450240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (549756541554710765768223490048000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-739118713119 : Int) * 549756541554710765768223490048000 ≤ (-369559845714495663407389424026663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 477324094912639148781343984320512 rfl
  have hInt80 : (-369559845714495663407389424026663 : Int) * 1099511627776 < ((-739118713119 : Int)+1) * 549756541554710765768223490048000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72432446642071616986879505727487 rfl
  have hBridge81 : (rdn ((q11EdgeS000G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P02AtanValue.lo))) = N3.frac (-739118713119) 1099511627776 := root129_rdn_cert (-739118713119 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748782707773553828841117450240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-739118713116 : Int)-1) * 2748782707773553828841117450240000 < (-1847799228567699146123788237969913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2143809049163122951819190454976511 rfl
  have hInt84 : (-1847799228567699146123788237969913 : Int) * 1099511627776 ≤ (-739118713116 : Int) * 2748782707773553828841117450240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 604973658610430877021926995263488 rfl
  have hBridge85 : (rup ((q11EdgeS000G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P02AtanValue.hi))) = N3.frac (-739118713116) 1099511627776 := root129_rup_cert (-739118713116 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G001082P02.g.lo = N3.frac (-739118713119) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-739118713119 : Int) * 1099511627776 = (-739118713119 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P02AtanValue.lo))) = q11EdgeS000G001082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G001082P02.g.hi = N3.frac (-184779678279) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-739118713116 : Int) * 274877906944 = (-184779678279 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G001082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082P02AtanValue.hi))) = q11EdgeS000G001082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G001082P02.l.lo = N3.frac (1418844607737) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1418844607737 : Int) * 2199023255552 = (1418844607737 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P02LogValue.lo) = q11EdgeS000G001082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G001082P02.l.hi = N3.frac (1418844607739) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1418844607739 : Int) * 2199023255552 = (1418844607739 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082P02LogValue.hi) = q11EdgeS000G001082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G001082P02.a.lo = N3.frac (1725589319765) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1725589319765 : Int) * 1099511627776 = (1725589319765 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G001082P02AtanValue.lo = q11EdgeS000G001082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G001082P02.a.hi = N3.frac (1725589319767) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1725589319767 : Int) * 1099511627776 = (1725589319767 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G001082P02AtanValue.hi = q11EdgeS000G001082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G001082P02_exact : edge (q11EdgeS000G001082X - pinnedEdge 2) q11EdgeS000G001082Y = q11EdgeS000G001082P02 := by
  rw [q11EdgeS000G001082P02U_exact]
  exact q11EdgeS000G001082P02AtU_exact

end Li2Lean.P0.Q11Data
end
