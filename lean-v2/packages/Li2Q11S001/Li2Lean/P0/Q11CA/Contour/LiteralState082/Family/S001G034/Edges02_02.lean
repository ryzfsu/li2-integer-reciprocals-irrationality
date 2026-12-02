/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G034.Coordinates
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
def q11EdgeS001G034082P02U : Rat := ((380854484477246653429 : Rat) / 200654437900266605000)
def q11EdgeS001G034082P02LogArgument : Rat := ((145736525904986932748721619481180037458041 : Rat) / 40262203449071947362832730078226025000000)
def q11EdgeS001G034082P02AtanArgument : Rat := ((380854484477246653429 : Rat) / 26198999190000000000)
theorem q11EdgeS001G034082P02U_exact : q11EdgeS001G034082X - pinnedEdge 2 = q11EdgeS001G034082P02U := by
  have hBridge1 : q11EdgeS001G034082X = N3.frac (481181703427379955929) (200654437900266605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481181703427379955929 : Int) * 32 - (16 : Int) * 200654437900266605000) * (200654437900266605000 : Int) = (380854484477246653429 : Int) * 200654437900266605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G034082X - pinnedEdge 2) = N3.frac (380854484477246653429) (200654437900266605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G034082P02U = N3.frac (380854484477246653429) (200654437900266605000) := rfl
  have hInt9 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (380854484477246653429 : Int) * 200654437900266605000 = (380854484477246653429 : Int) * 200654437900266605000 := rfl
  have hBridge12 : (q11EdgeS001G034082X - pinnedEdge 2) = q11EdgeS001G034082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G034082P02LogArgument_exact : q11EdgeS001G034082P02U ^ 2 + q11EdgeS001G034082Y ^ 2 = q11EdgeS001G034082P02LogArgument := by
  have hBridge1 : q11EdgeS001G034082P02U = N3.frac (380854484477246653429) (200654437900266605000) := rfl
  have hInt2 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (380854484477246653429 : Int) * (380854484477246653429 : Int) * (40262203449071947362832730078226025000000 : Int) = (145050138346429312092621619481180037458041 : Int) * 200654437900266605000 * 200654437900266605000 := rfl
  have hBridge6 : (q11EdgeS001G034082P02U * q11EdgeS001G034082P02U) = N3.frac (145050138346429312092621619481180037458041) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P02U ^ 2) = (q11EdgeS001G034082P02U * q11EdgeS001G034082P02U) := pow_two q11EdgeS001G034082P02U
  have hBridge8 : (q11EdgeS001G034082P02U ^ 2) = N3.frac (145050138346429312092621619481180037458041) (40262203449071947362832730078226025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
  have hInt10 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1610488137962877894513309203129041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5239799838000000 : Int) * (5239799838000000 : Int) * (1610488137962877894513309203129041 : Int) = (27455502342304826244000000000000 : Int) * 40130887580053321 * 40130887580053321 := rfl
  have hBridge14 : (q11EdgeS001G034082Y * q11EdgeS001G034082Y) = N3.frac (27455502342304826244000000000000) (1610488137962877894513309203129041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G034082Y ^ 2) = (q11EdgeS001G034082Y * q11EdgeS001G034082Y) := pow_two q11EdgeS001G034082Y
  have hBridge16 : (q11EdgeS001G034082Y ^ 2) = N3.frac (27455502342304826244000000000000) (1610488137962877894513309203129041) := hBridge15.trans hBridge14
  have hInt17 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1610488137962877894513309203129041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((145050138346429312092621619481180037458041 : Int) * 1610488137962877894513309203129041 + (27455502342304826244000000000000 : Int) * 40262203449071947362832730078226025000000) * (40262203449071947362832730078226025000000 : Int) = (145736525904986932748721619481180037458041 : Int) * 40262203449071947362832730078226025000000 * 1610488137962877894513309203129041 := rfl
  have hBridge21 : ((q11EdgeS001G034082P02U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = N3.frac (145736525904986932748721619481180037458041) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G034082P02LogArgument = N3.frac (145736525904986932748721619481180037458041) (40262203449071947362832730078226025000000) := rfl
  have hInt23 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145736525904986932748721619481180037458041 : Int) * 40262203449071947362832730078226025000000 = (145736525904986932748721619481180037458041 : Int) * 40262203449071947362832730078226025000000 := rfl
  have hBridge26 : ((q11EdgeS001G034082P02U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = q11EdgeS001G034082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G034082P02AtanArgument_exact : q11EdgeS001G034082P02U / q11EdgeS001G034082Y = q11EdgeS001G034082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G034082P02U = N3.frac (380854484477246653429) (200654437900266605000) := rfl
  have hBridge2 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5239799838000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (380854484477246653429 : Int) * 40130887580053321 * (26198999190000000000 : Int) = (380854484477246653429 : Int) * 200654437900266605000 * (5239799838000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G034082P02U / q11EdgeS001G034082Y) = N3.frac (380854484477246653429) (26198999190000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G034082P02AtanArgument = N3.frac (380854484477246653429) (26198999190000000000) := rfl
  have hInt10 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (380854484477246653429 : Int) * 26198999190000000000 = (380854484477246653429 : Int) * 26198999190000000000 := rfl
  have hBridge13 : (q11EdgeS001G034082P02U / q11EdgeS001G034082Y) = q11EdgeS001G034082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G034082P02LogK : Int := 2
def q11EdgeS001G034082P02LogDown : Rat := ((497485827579 : Rat) / 549755813888)
def q11EdgeS001G034082P02LogUp : Rat := ((994971655159 : Rat) / 1099511627776)
def q11EdgeS001G034082P02LogY : Rat := ((-52269986309 : Rat) / 1047241641467)
theorem q11EdgeS001G034082P02LogK_exact : logRed q11EdgeS001G034082P02LogArgument = q11EdgeS001G034082P02LogK := by
  have hBridge1 : q11EdgeS001G034082P02LogArgument = N3.frac (145736525904986932748721619481180037458041) (40262203449071947362832730078226025000000) := rfl
  have hInt2 : (40262203449071947362832730078226025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10957523064199012976779568493913051120439 : Int) * 145736525904986932748721619481180037458041 + (39662790585221693957205076089815612601780 : Int) * 40262203449071947362832730078226025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G034082P02LogArgument.num = (145736525904986932748721619481180037458041 : Int) ∧ q11EdgeS001G034082P02LogArgument.den = (40262203449071947362832730078226025000000 : Nat) := N3.canonical hInt2 (-10957523064199012976779568493913051120439) (39662790585221693957205076089815612601780) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 145736525904986932748721619481180037458041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145736525904986932748721619481180037458041 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145736525904986932748721619481180037458041 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40262203449071947362832730078226025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40262203449071947362832730078226025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40262203449071947362832730078226025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (161048813796287789451330920312904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145736525904986932748721619481180037458041 : Int) * 1 * (161048813796287789451330920312904100000000 : Int) = (145736525904986932748721619481180037458041 : Int) * 40262203449071947362832730078226025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G034082P02LogArgument / pow2z (2 : Int)) = N3.frac (145736525904986932748721619481180037458041) (161048813796287789451330920312904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (161048813796287789451330920312904100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161048813796287789451330920312904099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (145736525904986932748721619481180037458041 : Int) * 3 ≤ (4 : Int) * 161048813796287789451330920312904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206985677470190359559158822808076287625877 rfl
  have hBridge42 : (q11EdgeS001G034082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (161048813796287789451330920312904100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161048813796287789451330920312904099999999 rfl
  have hInt45 : (2 : Int) * 161048813796287789451330920312904100000000 ≤ (145736525904986932748721619481180037458041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115111950122385219343503017817731912374123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G034082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G034082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G034082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145736525904986932748721619481180037458041 : Int) - (Nat.log2 40262203449071947362832730078226025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G034082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G034082P02LogDown_exact : rdn (q11EdgeS001G034082P02LogArgument / pow2z q11EdgeS001G034082P02LogK) = q11EdgeS001G034082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G034082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G034082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P02LogArgument = N3.frac (145736525904986932748721619481180037458041) (40262203449071947362832730078226025000000) := rfl
  have hInt10 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (161048813796287789451330920312904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145736525904986932748721619481180037458041 : Int) * 1 * (161048813796287789451330920312904100000000 : Int) = (145736525904986932748721619481180037458041 : Int) * 40262203449071947362832730078226025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P02LogArgument / pow2z q11EdgeS001G034082P02LogK) = N3.frac (145736525904986932748721619481180037458041) (161048813796287789451330920312904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (161048813796287789451330920312904100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (994971655158 : Int) * 161048813796287789451330920312904100000000 ≤ (145736525904986932748721619481180037458041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86366636060611349121539940082965410146816 rfl
  have hInt18 : (145736525904986932748721619481180037458041 : Int) * 1099511627776 < ((994971655158 : Int)+1) * 161048813796287789451330920312904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74682177735676440329790980229938689853183 rfl
  have hBridge19 : (rdn (q11EdgeS001G034082P02LogArgument / pow2z q11EdgeS001G034082P02LogK)) = N3.frac (994971655158) 1099511627776 := root129_rdn_cert (994971655158 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082P02LogDown = N3.frac (497485827579) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (994971655158 : Int) * 549755813888 = (497485827579 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G034082P02LogArgument / pow2z q11EdgeS001G034082P02LogK)) = q11EdgeS001G034082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082P02LogUp_exact : rup (q11EdgeS001G034082P02LogArgument / pow2z q11EdgeS001G034082P02LogK) = q11EdgeS001G034082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G034082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G034082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P02LogArgument = N3.frac (145736525904986932748721619481180037458041) (40262203449071947362832730078226025000000) := rfl
  have hInt10 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (161048813796287789451330920312904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145736525904986932748721619481180037458041 : Int) * 1 * (161048813796287789451330920312904100000000 : Int) = (145736525904986932748721619481180037458041 : Int) * 40262203449071947362832730078226025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P02LogArgument / pow2z q11EdgeS001G034082P02LogK) = N3.frac (145736525904986932748721619481180037458041) (161048813796287789451330920312904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (161048813796287789451330920312904100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((994971655159 : Int)-1) * 161048813796287789451330920312904100000000 < (145736525904986932748721619481180037458041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86366636060611349121539940082965410146815 rfl
  have hInt18 : (145736525904986932748721619481180037458041 : Int) * 1099511627776 ≤ (994971655159 : Int) * 161048813796287789451330920312904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74682177735676440329790980229938689853184 rfl
  have hBridge19 : (rup (q11EdgeS001G034082P02LogArgument / pow2z q11EdgeS001G034082P02LogK)) = N3.frac (994971655159) 1099511627776 := root129_rup_cert (994971655159 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082P02LogUp = N3.frac (994971655159) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (994971655159 : Int) * 1099511627776 = (994971655159 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G034082P02LogArgument / pow2z q11EdgeS001G034082P02LogK)) = q11EdgeS001G034082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082P02LogY_exact : logCoordinate q11EdgeS001G034082P02LogDown = q11EdgeS001G034082P02LogY := by
  have hBridge1 : q11EdgeS001G034082P02LogDown = N3.frac (497485827579) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((497485827579 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-52269986309 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G034082P02LogDown - (1 : Rat)) = N3.frac (-52269986309) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((497485827579 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1047241641467 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G034082P02LogDown + (1 : Rat)) = N3.frac (1047241641467) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-52269986309 : Int) * 549755813888 * (1047241641467 : Int) = (-52269986309 : Int) * 549755813888 * (1047241641467 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G034082P02LogDown - (1 : Rat)) / (q11EdgeS001G034082P02LogDown + (1 : Rat))) = N3.frac (-52269986309) (1047241641467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G034082P02LogDown = ((q11EdgeS001G034082P02LogDown - (1 : Rat)) / (q11EdgeS001G034082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G034082P02LogDown = N3.frac (-52269986309) (1047241641467) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G034082P02LogY = N3.frac (-52269986309) (1047241641467) := rfl
  have hInt23 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-52269986309 : Int) * 1047241641467 = (-52269986309 : Int) * 1047241641467 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G034082P02LogDown = q11EdgeS001G034082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G034082P02LogH0 : Rat := ((786023003811719446411132808611003844963965548040191429163460753506501931555090938609325019335599716230782929275640373990036 : Rat) / 785369852562292910568430923700822366576600858372669484218650559327907302472349542694309511199405252762400563597863869627255)
def q11EdgeS001G034082P02LogH1 : Rat := ((239061141704205863788122039648346828606339272064835049091168460535538370687933502422442941938875301 : Rat) / 716111125251687356985287943722416339443635638327192085525350837505776009801919231296769830418849295)
def q11EdgeS001G034082P02LogH2 : Rat := ((130824843009595443075184343920239393369043797033478728212882746677372842656 : Rat) / 652960057017929747112101411925041950461878383334618705678245830392182679655)
def q11EdgeS001G034082P02LogH3 : Rat := ((17043828548540178271950420527203329632273072428745 : Rat) / 119075607409676519643833730523075809454016134048179)
def q11EdgeS001G034082P02LogH4 : Rat := ((12088454975066149740024308 : Rat) / 108574790506627160817296811)
def q11EdgeS001G034082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082P02LogP1 : Rat := ((2732151468743047443481 : Rat) / 1096715055622496573912089)
def q11EdgeS001G034082P02LogP2 : Rat := ((7464651648154791351552641863479649889397361 : Rat) / 1202783913229055753978118490132078883373900343921)
def q11EdgeS001G034082P02LogP3 : Rat := ((20394558964161323006015905371316340290093167160661601498798053641 : Rat) / 1319111226298847973963841236212205960529047239059835769046961273519560969)
def q11EdgeS001G034082P02LogP4 : Rat := ((55721024228300042938951111252469812685345815195045752156208089077045986640243753764321 : Rat) / 1446689141922600721182399886307911796855829572378165829344143106072274767276604507670242081654241)
def q11EdgeS001G034082P02LogP5 : Rat := ((152238278185216894061099520785056866325744297335774109533828725401825121454401700937524547878485589241841401 : Rat) / 1586605762752106890037234189294590639548688602773069665088182948137186469641110187261231335756374248004849623430028019449)
def q11EdgeS001G034082P02LogP6 : Rat := ((415938035342652976412908242746580840526612774789113180189104619300386098556468823226290178168286224465731090093376798049913356881 : Rat) / 1740054427347650510735427497080769930916612051204591053971736144038674572370756997480319525155770761858686855113959077455579340280650674508218961)
theorem q11EdgeS001G034082P02LogH6_exact : hsum (q11EdgeS001G034082P02LogY ^ 2) 6 0 = q11EdgeS001G034082P02LogH6 := by
  have hBridge1 : q11EdgeS001G034082P02LogY = N3.frac (-52269986309) (1047241641467) := rfl
  have hInt2 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52269986309 : Int) * (-52269986309 : Int) * (1096715055622496573912089 : Int) = (2732151468743047443481 : Int) * 1047241641467 * 1047241641467 := rfl
  have hBridge6 : (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) = N3.frac (2732151468743047443481) (1096715055622496573912089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P02LogY ^ 2) = (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) := pow_two q11EdgeS001G034082P02LogY
  have hBridge8 : (q11EdgeS001G034082P02LogY ^ 2) = N3.frac (2732151468743047443481) (1096715055622496573912089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G034082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G034082P02LogH5_exact : hsum (q11EdgeS001G034082P02LogY ^ 2) 5 1 = q11EdgeS001G034082P02LogH5 := by
  have hBridge1 : q11EdgeS001G034082P02LogY = N3.frac (-52269986309) (1047241641467) := rfl
  have hInt2 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52269986309 : Int) * (-52269986309 : Int) * (1096715055622496573912089 : Int) = (2732151468743047443481 : Int) * 1047241641467 * 1047241641467 := rfl
  have hBridge6 : (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) = N3.frac (2732151468743047443481) (1096715055622496573912089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P02LogY ^ 2) = (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) := pow_two q11EdgeS001G034082P02LogY
  have hBridge8 : (q11EdgeS001G034082P02LogY ^ 2) = N3.frac (2732151468743047443481) (1096715055622496573912089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2732151468743047443481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1096715055622496573912089 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G034082P02LogY ^ 2) * q11EdgeS001G034082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082P02LogY ^ 2) * q11EdgeS001G034082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082P02LogY ^ 2) * q11EdgeS001G034082P02LogH6)) = q11EdgeS001G034082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P02LogY ^ 2) 5 0 q11EdgeS001G034082P02LogH6 q11EdgeS001G034082P02LogH5 q11EdgeS001G034082P02LogH6_exact hBridge32
theorem q11EdgeS001G034082P02LogH4_exact : hsum (q11EdgeS001G034082P02LogY ^ 2) 4 2 = q11EdgeS001G034082P02LogH4 := by
  have hBridge1 : q11EdgeS001G034082P02LogY = N3.frac (-52269986309) (1047241641467) := rfl
  have hInt2 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52269986309 : Int) * (-52269986309 : Int) * (1096715055622496573912089 : Int) = (2732151468743047443481 : Int) * 1047241641467 * 1047241641467 := rfl
  have hBridge6 : (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) = N3.frac (2732151468743047443481) (1096715055622496573912089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P02LogY ^ 2) = (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) := pow_two q11EdgeS001G034082P02LogY
  have hBridge8 : (q11EdgeS001G034082P02LogY ^ 2) = N3.frac (2732151468743047443481) (1096715055622496573912089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P02LogH4 = N3.frac (12088454975066149740024308) (108574790506627160817296811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12063865611847462313032979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2732151468743047443481 : Int) * (1 : Int) * (12063865611847462313032979 : Int) = (2732151468743047443481 : Int) * 1096715055622496573912089 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G034082P02LogY ^ 2) * q11EdgeS001G034082P02LogH5) = N3.frac (2732151468743047443481) (12063865611847462313032979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12063865611847462313032979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108574790506627160817296811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12063865611847462313032979 + (2732151468743047443481 : Int) * 9) * (108574790506627160817296811 : Int) = (12088454975066149740024308 : Int) * 9 * 12063865611847462313032979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082P02LogY ^ 2) * q11EdgeS001G034082P02LogH5)) = N3.frac (12088454975066149740024308) (108574790506627160817296811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108574790506627160817296811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108574790506627160817296811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12088454975066149740024308 : Int) * 108574790506627160817296811 = (12088454975066149740024308 : Int) * 108574790506627160817296811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082P02LogY ^ 2) * q11EdgeS001G034082P02LogH5)) = q11EdgeS001G034082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P02LogY ^ 2) 4 1 q11EdgeS001G034082P02LogH5 q11EdgeS001G034082P02LogH4 q11EdgeS001G034082P02LogH5_exact hBridge32
theorem q11EdgeS001G034082P02LogH3_exact : hsum (q11EdgeS001G034082P02LogY ^ 2) 3 3 = q11EdgeS001G034082P02LogH3 := by
  have hBridge1 : q11EdgeS001G034082P02LogY = N3.frac (-52269986309) (1047241641467) := rfl
  have hInt2 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52269986309 : Int) * (-52269986309 : Int) * (1096715055622496573912089 : Int) = (2732151468743047443481 : Int) * 1047241641467 * 1047241641467 := rfl
  have hBridge6 : (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) = N3.frac (2732151468743047443481) (1096715055622496573912089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P02LogY ^ 2) = (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) := pow_two q11EdgeS001G034082P02LogY
  have hBridge8 : (q11EdgeS001G034082P02LogY ^ 2) = N3.frac (2732151468743047443481) (1096715055622496573912089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P02LogH3 = N3.frac (17043828548540178271950420527203329632273072428745) (119075607409676519643833730523075809454016134048179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P02LogH4 = N3.frac (12088454975066149740024308) (108574790506627160817296811) := rfl
  have hInt19 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108574790506627160817296811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119075607409676519643833730523075809454016134048179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2732151468743047443481 : Int) * (12088454975066149740024308 : Int) * (119075607409676519643833730523075809454016134048179 : Int) = (33027490014961179974173309621071138842196136148 : Int) * 1096715055622496573912089 * 108574790506627160817296811 := rfl
  have hBridge23 : ((q11EdgeS001G034082P02LogY ^ 2) * q11EdgeS001G034082P02LogH4) = N3.frac (33027490014961179974173309621071138842196136148) (119075607409676519643833730523075809454016134048179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119075607409676519643833730523075809454016134048179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119075607409676519643833730523075809454016134048179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119075607409676519643833730523075809454016134048179 + (33027490014961179974173309621071138842196136148 : Int) * 7) * (119075607409676519643833730523075809454016134048179 : Int) = (17043828548540178271950420527203329632273072428745 : Int) * 7 * 119075607409676519643833730523075809454016134048179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082P02LogY ^ 2) * q11EdgeS001G034082P02LogH4)) = N3.frac (17043828548540178271950420527203329632273072428745) (119075607409676519643833730523075809454016134048179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119075607409676519643833730523075809454016134048179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119075607409676519643833730523075809454016134048179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17043828548540178271950420527203329632273072428745 : Int) * 119075607409676519643833730523075809454016134048179 = (17043828548540178271950420527203329632273072428745 : Int) * 119075607409676519643833730523075809454016134048179 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082P02LogY ^ 2) * q11EdgeS001G034082P02LogH4)) = q11EdgeS001G034082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P02LogY ^ 2) 3 2 q11EdgeS001G034082P02LogH4 q11EdgeS001G034082P02LogH3 q11EdgeS001G034082P02LogH4_exact hBridge32
theorem q11EdgeS001G034082P02LogH2_exact : hsum (q11EdgeS001G034082P02LogY ^ 2) 2 4 = q11EdgeS001G034082P02LogH2 := by
  have hBridge1 : q11EdgeS001G034082P02LogY = N3.frac (-52269986309) (1047241641467) := rfl
  have hInt2 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52269986309 : Int) * (-52269986309 : Int) * (1096715055622496573912089 : Int) = (2732151468743047443481 : Int) * 1047241641467 * 1047241641467 := rfl
  have hBridge6 : (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) = N3.frac (2732151468743047443481) (1096715055622496573912089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P02LogY ^ 2) = (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) := pow_two q11EdgeS001G034082P02LogY
  have hBridge8 : (q11EdgeS001G034082P02LogY ^ 2) = N3.frac (2732151468743047443481) (1096715055622496573912089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P02LogH2 = N3.frac (130824843009595443075184343920239393369043797033478728212882746677372842656) (652960057017929747112101411925041950461878383334618705678245830392182679655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P02LogH3 = N3.frac (17043828548540178271950420527203329632273072428745) (119075607409676519643833730523075809454016134048179) := rfl
  have hInt19 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119075607409676519643833730523075809454016134048179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130592011403585949422420282385008390092375676666923741135649166078436535931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2732151468743047443481 : Int) * (17043828548540178271950420527203329632273072428745 : Int) * (130592011403585949422420282385008390092375676666923741135649166078436535931 : Int) = (46566321201898730552812307046200655333624073310997415446716119787261345 : Int) * 1096715055622496573912089 * 119075607409676519643833730523075809454016134048179 := rfl
  have hBridge23 : ((q11EdgeS001G034082P02LogY ^ 2) * q11EdgeS001G034082P02LogH3) = N3.frac (46566321201898730552812307046200655333624073310997415446716119787261345) (130592011403585949422420282385008390092375676666923741135649166078436535931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130592011403585949422420282385008390092375676666923741135649166078436535931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (652960057017929747112101411925041950461878383334618705678245830392182679655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 130592011403585949422420282385008390092375676666923741135649166078436535931 + (46566321201898730552812307046200655333624073310997415446716119787261345 : Int) * 5) * (652960057017929747112101411925041950461878383334618705678245830392182679655 : Int) = (130824843009595443075184343920239393369043797033478728212882746677372842656 : Int) * 5 * 130592011403585949422420282385008390092375676666923741135649166078436535931 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082P02LogY ^ 2) * q11EdgeS001G034082P02LogH3)) = N3.frac (130824843009595443075184343920239393369043797033478728212882746677372842656) (652960057017929747112101411925041950461878383334618705678245830392182679655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (652960057017929747112101411925041950461878383334618705678245830392182679655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (652960057017929747112101411925041950461878383334618705678245830392182679655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130824843009595443075184343920239393369043797033478728212882746677372842656 : Int) * 652960057017929747112101411925041950461878383334618705678245830392182679655 = (130824843009595443075184343920239393369043797033478728212882746677372842656 : Int) * 652960057017929747112101411925041950461878383334618705678245830392182679655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082P02LogY ^ 2) * q11EdgeS001G034082P02LogH3)) = q11EdgeS001G034082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P02LogY ^ 2) 2 3 q11EdgeS001G034082P02LogH3 q11EdgeS001G034082P02LogH2 q11EdgeS001G034082P02LogH3_exact hBridge32
theorem q11EdgeS001G034082P02LogH1_exact : hsum (q11EdgeS001G034082P02LogY ^ 2) 1 5 = q11EdgeS001G034082P02LogH1 := by
  have hBridge1 : q11EdgeS001G034082P02LogY = N3.frac (-52269986309) (1047241641467) := rfl
  have hInt2 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52269986309 : Int) * (-52269986309 : Int) * (1096715055622496573912089 : Int) = (2732151468743047443481 : Int) * 1047241641467 * 1047241641467 := rfl
  have hBridge6 : (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) = N3.frac (2732151468743047443481) (1096715055622496573912089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P02LogY ^ 2) = (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) := pow_two q11EdgeS001G034082P02LogY
  have hBridge8 : (q11EdgeS001G034082P02LogY ^ 2) = N3.frac (2732151468743047443481) (1096715055622496573912089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P02LogH1 = N3.frac (239061141704205863788122039648346828606339272064835049091168460535538370687933502422442941938875301) (716111125251687356985287943722416339443635638327192085525350837505776009801919231296769830418849295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P02LogH2 = N3.frac (130824843009595443075184343920239393369043797033478728212882746677372842656) (652960057017929747112101411925041950461878383334618705678245830392182679655) := rfl
  have hInt19 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (652960057017929747112101411925041950461878383334618705678245830392182679655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (716111125251687356985287943722416339443635638327192085525350837505776009801919231296769830418849295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2732151468743047443481 : Int) * (130824843009595443075184343920239393369043797033478728212882746677372842656 : Int) * (716111125251687356985287943722416339443635638327192085525350837505776009801919231296769830418849295 : Int) = (357433286976744793026058407541382125127392622437687249384848033613034087293758656852998465925536 : Int) * 1096715055622496573912089 * 652960057017929747112101411925041950461878383334618705678245830392182679655 := rfl
  have hBridge23 : ((q11EdgeS001G034082P02LogY ^ 2) * q11EdgeS001G034082P02LogH2) = N3.frac (357433286976744793026058407541382125127392622437687249384848033613034087293758656852998465925536) (716111125251687356985287943722416339443635638327192085525350837505776009801919231296769830418849295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (716111125251687356985287943722416339443635638327192085525350837505776009801919231296769830418849295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (716111125251687356985287943722416339443635638327192085525350837505776009801919231296769830418849295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 716111125251687356985287943722416339443635638327192085525350837505776009801919231296769830418849295 + (357433286976744793026058407541382125127392622437687249384848033613034087293758656852998465925536 : Int) * 3) * (716111125251687356985287943722416339443635638327192085525350837505776009801919231296769830418849295 : Int) = (239061141704205863788122039648346828606339272064835049091168460535538370687933502422442941938875301 : Int) * 3 * 716111125251687356985287943722416339443635638327192085525350837505776009801919231296769830418849295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082P02LogY ^ 2) * q11EdgeS001G034082P02LogH2)) = N3.frac (239061141704205863788122039648346828606339272064835049091168460535538370687933502422442941938875301) (716111125251687356985287943722416339443635638327192085525350837505776009801919231296769830418849295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (716111125251687356985287943722416339443635638327192085525350837505776009801919231296769830418849295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (716111125251687356985287943722416339443635638327192085525350837505776009801919231296769830418849295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (239061141704205863788122039648346828606339272064835049091168460535538370687933502422442941938875301 : Int) * 716111125251687356985287943722416339443635638327192085525350837505776009801919231296769830418849295 = (239061141704205863788122039648346828606339272064835049091168460535538370687933502422442941938875301 : Int) * 716111125251687356985287943722416339443635638327192085525350837505776009801919231296769830418849295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082P02LogY ^ 2) * q11EdgeS001G034082P02LogH2)) = q11EdgeS001G034082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P02LogY ^ 2) 1 4 q11EdgeS001G034082P02LogH2 q11EdgeS001G034082P02LogH1 q11EdgeS001G034082P02LogH2_exact hBridge32
theorem q11EdgeS001G034082P02LogH0_exact : hsum (q11EdgeS001G034082P02LogY ^ 2) 0 6 = q11EdgeS001G034082P02LogH0 := by
  have hBridge1 : q11EdgeS001G034082P02LogY = N3.frac (-52269986309) (1047241641467) := rfl
  have hInt2 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52269986309 : Int) * (-52269986309 : Int) * (1096715055622496573912089 : Int) = (2732151468743047443481 : Int) * 1047241641467 * 1047241641467 := rfl
  have hBridge6 : (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) = N3.frac (2732151468743047443481) (1096715055622496573912089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P02LogY ^ 2) = (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) := pow_two q11EdgeS001G034082P02LogY
  have hBridge8 : (q11EdgeS001G034082P02LogY ^ 2) = N3.frac (2732151468743047443481) (1096715055622496573912089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P02LogH0 = N3.frac (786023003811719446411132808611003844963965548040191429163460753506501931555090938609325019335599716230782929275640373990036) (785369852562292910568430923700822366576600858372669484218650559327907302472349542694309511199405252762400563597863869627255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P02LogH1 = N3.frac (239061141704205863788122039648346828606339272064835049091168460535538370687933502422442941938875301) (716111125251687356985287943722416339443635638327192085525350837505776009801919231296769830418849295) := rfl
  have hInt19 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (716111125251687356985287943722416339443635638327192085525350837505776009801919231296769830418849295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (785369852562292910568430923700822366576600858372669484218650559327907302472349542694309511199405252762400563597863869627255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2732151468743047443481 : Int) * (239061141704205863788122039648346828606339272064835049091168460535538370687933502422442941938875301 : Int) * (785369852562292910568430923700822366576600858372669484218650559327907302472349542694309511199405252762400563597863869627255 : Int) = (653151249426535842701884910181478387364689667521944944810194178594629082741395915015508136194463468382365677776504362781 : Int) * 1096715055622496573912089 * 716111125251687356985287943722416339443635638327192085525350837505776009801919231296769830418849295 := rfl
  have hBridge23 : ((q11EdgeS001G034082P02LogY ^ 2) * q11EdgeS001G034082P02LogH1) = N3.frac (653151249426535842701884910181478387364689667521944944810194178594629082741395915015508136194463468382365677776504362781) (785369852562292910568430923700822366576600858372669484218650559327907302472349542694309511199405252762400563597863869627255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (785369852562292910568430923700822366576600858372669484218650559327907302472349542694309511199405252762400563597863869627255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (785369852562292910568430923700822366576600858372669484218650559327907302472349542694309511199405252762400563597863869627255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 785369852562292910568430923700822366576600858372669484218650559327907302472349542694309511199405252762400563597863869627255 + (653151249426535842701884910181478387364689667521944944810194178594629082741395915015508136194463468382365677776504362781 : Int) * 1) * (785369852562292910568430923700822366576600858372669484218650559327907302472349542694309511199405252762400563597863869627255 : Int) = (786023003811719446411132808611003844963965548040191429163460753506501931555090938609325019335599716230782929275640373990036 : Int) * 1 * 785369852562292910568430923700822366576600858372669484218650559327907302472349542694309511199405252762400563597863869627255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082P02LogY ^ 2) * q11EdgeS001G034082P02LogH1)) = N3.frac (786023003811719446411132808611003844963965548040191429163460753506501931555090938609325019335599716230782929275640373990036) (785369852562292910568430923700822366576600858372669484218650559327907302472349542694309511199405252762400563597863869627255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (785369852562292910568430923700822366576600858372669484218650559327907302472349542694309511199405252762400563597863869627255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (785369852562292910568430923700822366576600858372669484218650559327907302472349542694309511199405252762400563597863869627255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (786023003811719446411132808611003844963965548040191429163460753506501931555090938609325019335599716230782929275640373990036 : Int) * 785369852562292910568430923700822366576600858372669484218650559327907302472349542694309511199405252762400563597863869627255 = (786023003811719446411132808611003844963965548040191429163460753506501931555090938609325019335599716230782929275640373990036 : Int) * 785369852562292910568430923700822366576600858372669484218650559327907302472349542694309511199405252762400563597863869627255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082P02LogY ^ 2) * q11EdgeS001G034082P02LogH1)) = q11EdgeS001G034082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P02LogY ^ 2) 0 5 q11EdgeS001G034082P02LogH1 q11EdgeS001G034082P02LogH0 q11EdgeS001G034082P02LogH1_exact hBridge32
theorem q11EdgeS001G034082P02LogP0_exact : (q11EdgeS001G034082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G034082P02LogP0 := by
  have hBridge1 : q11EdgeS001G034082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G034082P02LogP1_exact : (q11EdgeS001G034082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G034082P02LogP1 := by
  have hBridge1 : q11EdgeS001G034082P02LogP1 = N3.frac (2732151468743047443481) (1096715055622496573912089) := rfl
  have hBridge2 : q11EdgeS001G034082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082P02LogY = N3.frac (-52269986309) (1047241641467) := rfl
  have hInt4 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52269986309 : Int) * (-52269986309 : Int) * (1096715055622496573912089 : Int) = (2732151468743047443481 : Int) * 1047241641467 * 1047241641467 := rfl
  have hBridge8 : (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) = N3.frac (2732151468743047443481) (1096715055622496573912089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P02LogY ^ 2) = (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) := pow_two q11EdgeS001G034082P02LogY
  have hBridge10 : (q11EdgeS001G034082P02LogY ^ 2) = N3.frac (2732151468743047443481) (1096715055622496573912089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2732151468743047443481 : Int) * (1096715055622496573912089 : Int) = (2732151468743047443481 : Int) * 1 * 1096715055622496573912089 := rfl
  have hBridge15 : (q11EdgeS001G034082P02LogP0 * (q11EdgeS001G034082P02LogY ^ 2)) = N3.frac (2732151468743047443481) (1096715055622496573912089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2732151468743047443481 : Int) * 1096715055622496573912089 = (2732151468743047443481 : Int) * 1096715055622496573912089 := rfl
  have hBridge19 : (q11EdgeS001G034082P02LogP0 * (q11EdgeS001G034082P02LogY ^ 2)) = q11EdgeS001G034082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P02LogY ^ 2) 0 q11EdgeS001G034082P02LogP0 q11EdgeS001G034082P02LogP1 q11EdgeS001G034082P02LogP0_exact hBridge19
theorem q11EdgeS001G034082P02LogP2_exact : (q11EdgeS001G034082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G034082P02LogP2 := by
  have hBridge1 : q11EdgeS001G034082P02LogP2 = N3.frac (7464651648154791351552641863479649889397361) (1202783913229055753978118490132078883373900343921) := rfl
  have hBridge2 : q11EdgeS001G034082P02LogP1 = N3.frac (2732151468743047443481) (1096715055622496573912089) := rfl
  have hBridge3 : q11EdgeS001G034082P02LogY = N3.frac (-52269986309) (1047241641467) := rfl
  have hInt4 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52269986309 : Int) * (-52269986309 : Int) * (1096715055622496573912089 : Int) = (2732151468743047443481 : Int) * 1047241641467 * 1047241641467 := rfl
  have hBridge8 : (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) = N3.frac (2732151468743047443481) (1096715055622496573912089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P02LogY ^ 2) = (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) := pow_two q11EdgeS001G034082P02LogY
  have hBridge10 : (q11EdgeS001G034082P02LogY ^ 2) = N3.frac (2732151468743047443481) (1096715055622496573912089) := hBridge9.trans hBridge8
  have hInt11 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1202783913229055753978118490132078883373900343921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2732151468743047443481 : Int) * (2732151468743047443481 : Int) * (1202783913229055753978118490132078883373900343921 : Int) = (7464651648154791351552641863479649889397361 : Int) * 1096715055622496573912089 * 1096715055622496573912089 := rfl
  have hBridge15 : (q11EdgeS001G034082P02LogP1 * (q11EdgeS001G034082P02LogY ^ 2)) = N3.frac (7464651648154791351552641863479649889397361) (1202783913229055753978118490132078883373900343921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1202783913229055753978118490132078883373900343921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1202783913229055753978118490132078883373900343921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7464651648154791351552641863479649889397361 : Int) * 1202783913229055753978118490132078883373900343921 = (7464651648154791351552641863479649889397361 : Int) * 1202783913229055753978118490132078883373900343921 := rfl
  have hBridge19 : (q11EdgeS001G034082P02LogP1 * (q11EdgeS001G034082P02LogY ^ 2)) = q11EdgeS001G034082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P02LogY ^ 2) 1 q11EdgeS001G034082P02LogP1 q11EdgeS001G034082P02LogP2 q11EdgeS001G034082P02LogP1_exact hBridge19
theorem q11EdgeS001G034082P02LogP3_exact : (q11EdgeS001G034082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G034082P02LogP3 := by
  have hBridge1 : q11EdgeS001G034082P02LogP3 = N3.frac (20394558964161323006015905371316340290093167160661601498798053641) (1319111226298847973963841236212205960529047239059835769046961273519560969) := rfl
  have hBridge2 : q11EdgeS001G034082P02LogP2 = N3.frac (7464651648154791351552641863479649889397361) (1202783913229055753978118490132078883373900343921) := rfl
  have hBridge3 : q11EdgeS001G034082P02LogY = N3.frac (-52269986309) (1047241641467) := rfl
  have hInt4 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52269986309 : Int) * (-52269986309 : Int) * (1096715055622496573912089 : Int) = (2732151468743047443481 : Int) * 1047241641467 * 1047241641467 := rfl
  have hBridge8 : (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) = N3.frac (2732151468743047443481) (1096715055622496573912089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P02LogY ^ 2) = (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) := pow_two q11EdgeS001G034082P02LogY
  have hBridge10 : (q11EdgeS001G034082P02LogY ^ 2) = N3.frac (2732151468743047443481) (1096715055622496573912089) := hBridge9.trans hBridge8
  have hInt11 : (1202783913229055753978118490132078883373900343921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1319111226298847973963841236212205960529047239059835769046961273519560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7464651648154791351552641863479649889397361 : Int) * (2732151468743047443481 : Int) * (1319111226298847973963841236212205960529047239059835769046961273519560969 : Int) = (20394558964161323006015905371316340290093167160661601498798053641 : Int) * 1202783913229055753978118490132078883373900343921 * 1096715055622496573912089 := rfl
  have hBridge15 : (q11EdgeS001G034082P02LogP2 * (q11EdgeS001G034082P02LogY ^ 2)) = N3.frac (20394558964161323006015905371316340290093167160661601498798053641) (1319111226298847973963841236212205960529047239059835769046961273519560969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1319111226298847973963841236212205960529047239059835769046961273519560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1319111226298847973963841236212205960529047239059835769046961273519560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20394558964161323006015905371316340290093167160661601498798053641 : Int) * 1319111226298847973963841236212205960529047239059835769046961273519560969 = (20394558964161323006015905371316340290093167160661601498798053641 : Int) * 1319111226298847973963841236212205960529047239059835769046961273519560969 := rfl
  have hBridge19 : (q11EdgeS001G034082P02LogP2 * (q11EdgeS001G034082P02LogY ^ 2)) = q11EdgeS001G034082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P02LogY ^ 2) 2 q11EdgeS001G034082P02LogP2 q11EdgeS001G034082P02LogP3 q11EdgeS001G034082P02LogP2_exact hBridge19
theorem q11EdgeS001G034082P02LogP4_exact : (q11EdgeS001G034082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G034082P02LogP4 := by
  have hBridge1 : q11EdgeS001G034082P02LogP4 = N3.frac (55721024228300042938951111252469812685345815195045752156208089077045986640243753764321) (1446689141922600721182399886307911796855829572378165829344143106072274767276604507670242081654241) := rfl
  have hBridge2 : q11EdgeS001G034082P02LogP3 = N3.frac (20394558964161323006015905371316340290093167160661601498798053641) (1319111226298847973963841236212205960529047239059835769046961273519560969) := rfl
  have hBridge3 : q11EdgeS001G034082P02LogY = N3.frac (-52269986309) (1047241641467) := rfl
  have hInt4 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52269986309 : Int) * (-52269986309 : Int) * (1096715055622496573912089 : Int) = (2732151468743047443481 : Int) * 1047241641467 * 1047241641467 := rfl
  have hBridge8 : (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) = N3.frac (2732151468743047443481) (1096715055622496573912089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P02LogY ^ 2) = (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) := pow_two q11EdgeS001G034082P02LogY
  have hBridge10 : (q11EdgeS001G034082P02LogY ^ 2) = N3.frac (2732151468743047443481) (1096715055622496573912089) := hBridge9.trans hBridge8
  have hInt11 : (1319111226298847973963841236212205960529047239059835769046961273519560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1446689141922600721182399886307911796855829572378165829344143106072274767276604507670242081654241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20394558964161323006015905371316340290093167160661601498798053641 : Int) * (2732151468743047443481 : Int) * (1446689141922600721182399886307911796855829572378165829344143106072274767276604507670242081654241 : Int) = (55721024228300042938951111252469812685345815195045752156208089077045986640243753764321 : Int) * 1319111226298847973963841236212205960529047239059835769046961273519560969 * 1096715055622496573912089 := rfl
  have hBridge15 : (q11EdgeS001G034082P02LogP3 * (q11EdgeS001G034082P02LogY ^ 2)) = N3.frac (55721024228300042938951111252469812685345815195045752156208089077045986640243753764321) (1446689141922600721182399886307911796855829572378165829344143106072274767276604507670242081654241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1446689141922600721182399886307911796855829572378165829344143106072274767276604507670242081654241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1446689141922600721182399886307911796855829572378165829344143106072274767276604507670242081654241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55721024228300042938951111252469812685345815195045752156208089077045986640243753764321 : Int) * 1446689141922600721182399886307911796855829572378165829344143106072274767276604507670242081654241 = (55721024228300042938951111252469812685345815195045752156208089077045986640243753764321 : Int) * 1446689141922600721182399886307911796855829572378165829344143106072274767276604507670242081654241 := rfl
  have hBridge19 : (q11EdgeS001G034082P02LogP3 * (q11EdgeS001G034082P02LogY ^ 2)) = q11EdgeS001G034082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P02LogY ^ 2) 3 q11EdgeS001G034082P02LogP3 q11EdgeS001G034082P02LogP4 q11EdgeS001G034082P02LogP3_exact hBridge19
theorem q11EdgeS001G034082P02LogP5_exact : (q11EdgeS001G034082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G034082P02LogP5 := by
  have hBridge1 : q11EdgeS001G034082P02LogP5 = N3.frac (152238278185216894061099520785056866325744297335774109533828725401825121454401700937524547878485589241841401) (1586605762752106890037234189294590639548688602773069665088182948137186469641110187261231335756374248004849623430028019449) := rfl
  have hBridge2 : q11EdgeS001G034082P02LogP4 = N3.frac (55721024228300042938951111252469812685345815195045752156208089077045986640243753764321) (1446689141922600721182399886307911796855829572378165829344143106072274767276604507670242081654241) := rfl
  have hBridge3 : q11EdgeS001G034082P02LogY = N3.frac (-52269986309) (1047241641467) := rfl
  have hInt4 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52269986309 : Int) * (-52269986309 : Int) * (1096715055622496573912089 : Int) = (2732151468743047443481 : Int) * 1047241641467 * 1047241641467 := rfl
  have hBridge8 : (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) = N3.frac (2732151468743047443481) (1096715055622496573912089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P02LogY ^ 2) = (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) := pow_two q11EdgeS001G034082P02LogY
  have hBridge10 : (q11EdgeS001G034082P02LogY ^ 2) = N3.frac (2732151468743047443481) (1096715055622496573912089) := hBridge9.trans hBridge8
  have hInt11 : (1446689141922600721182399886307911796855829572378165829344143106072274767276604507670242081654241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1586605762752106890037234189294590639548688602773069665088182948137186469641110187261231335756374248004849623430028019449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55721024228300042938951111252469812685345815195045752156208089077045986640243753764321 : Int) * (2732151468743047443481 : Int) * (1586605762752106890037234189294590639548688602773069665088182948137186469641110187261231335756374248004849623430028019449 : Int) = (152238278185216894061099520785056866325744297335774109533828725401825121454401700937524547878485589241841401 : Int) * 1446689141922600721182399886307911796855829572378165829344143106072274767276604507670242081654241 * 1096715055622496573912089 := rfl
  have hBridge15 : (q11EdgeS001G034082P02LogP4 * (q11EdgeS001G034082P02LogY ^ 2)) = N3.frac (152238278185216894061099520785056866325744297335774109533828725401825121454401700937524547878485589241841401) (1586605762752106890037234189294590639548688602773069665088182948137186469641110187261231335756374248004849623430028019449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1586605762752106890037234189294590639548688602773069665088182948137186469641110187261231335756374248004849623430028019449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1586605762752106890037234189294590639548688602773069665088182948137186469641110187261231335756374248004849623430028019449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (152238278185216894061099520785056866325744297335774109533828725401825121454401700937524547878485589241841401 : Int) * 1586605762752106890037234189294590639548688602773069665088182948137186469641110187261231335756374248004849623430028019449 = (152238278185216894061099520785056866325744297335774109533828725401825121454401700937524547878485589241841401 : Int) * 1586605762752106890037234189294590639548688602773069665088182948137186469641110187261231335756374248004849623430028019449 := rfl
  have hBridge19 : (q11EdgeS001G034082P02LogP4 * (q11EdgeS001G034082P02LogY ^ 2)) = q11EdgeS001G034082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P02LogY ^ 2) 4 q11EdgeS001G034082P02LogP4 q11EdgeS001G034082P02LogP5 q11EdgeS001G034082P02LogP4_exact hBridge19
theorem q11EdgeS001G034082P02LogP6_exact : (q11EdgeS001G034082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G034082P02LogP6 := by
  have hBridge1 : q11EdgeS001G034082P02LogP6 = N3.frac (415938035342652976412908242746580840526612774789113180189104619300386098556468823226290178168286224465731090093376798049913356881) (1740054427347650510735427497080769930916612051204591053971736144038674572370756997480319525155770761858686855113959077455579340280650674508218961) := rfl
  have hBridge2 : q11EdgeS001G034082P02LogP5 = N3.frac (152238278185216894061099520785056866325744297335774109533828725401825121454401700937524547878485589241841401) (1586605762752106890037234189294590639548688602773069665088182948137186469641110187261231335756374248004849623430028019449) := rfl
  have hBridge3 : q11EdgeS001G034082P02LogY = N3.frac (-52269986309) (1047241641467) := rfl
  have hInt4 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52269986309 : Int) * (-52269986309 : Int) * (1096715055622496573912089 : Int) = (2732151468743047443481 : Int) * 1047241641467 * 1047241641467 := rfl
  have hBridge8 : (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) = N3.frac (2732151468743047443481) (1096715055622496573912089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P02LogY ^ 2) = (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) := pow_two q11EdgeS001G034082P02LogY
  have hBridge10 : (q11EdgeS001G034082P02LogY ^ 2) = N3.frac (2732151468743047443481) (1096715055622496573912089) := hBridge9.trans hBridge8
  have hInt11 : (1586605762752106890037234189294590639548688602773069665088182948137186469641110187261231335756374248004849623430028019449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1740054427347650510735427497080769930916612051204591053971736144038674572370756997480319525155770761858686855113959077455579340280650674508218961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (152238278185216894061099520785056866325744297335774109533828725401825121454401700937524547878485589241841401 : Int) * (2732151468743047443481 : Int) * (1740054427347650510735427497080769930916612051204591053971736144038674572370756997480319525155770761858686855113959077455579340280650674508218961 : Int) = (415938035342652976412908242746580840526612774789113180189104619300386098556468823226290178168286224465731090093376798049913356881 : Int) * 1586605762752106890037234189294590639548688602773069665088182948137186469641110187261231335756374248004849623430028019449 * 1096715055622496573912089 := rfl
  have hBridge15 : (q11EdgeS001G034082P02LogP5 * (q11EdgeS001G034082P02LogY ^ 2)) = N3.frac (415938035342652976412908242746580840526612774789113180189104619300386098556468823226290178168286224465731090093376798049913356881) (1740054427347650510735427497080769930916612051204591053971736144038674572370756997480319525155770761858686855113959077455579340280650674508218961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1740054427347650510735427497080769930916612051204591053971736144038674572370756997480319525155770761858686855113959077455579340280650674508218961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1740054427347650510735427497080769930916612051204591053971736144038674572370756997480319525155770761858686855113959077455579340280650674508218961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (415938035342652976412908242746580840526612774789113180189104619300386098556468823226290178168286224465731090093376798049913356881 : Int) * 1740054427347650510735427497080769930916612051204591053971736144038674572370756997480319525155770761858686855113959077455579340280650674508218961 = (415938035342652976412908242746580840526612774789113180189104619300386098556468823226290178168286224465731090093376798049913356881 : Int) * 1740054427347650510735427497080769930916612051204591053971736144038674572370756997480319525155770761858686855113959077455579340280650674508218961 := rfl
  have hBridge19 : (q11EdgeS001G034082P02LogP5 * (q11EdgeS001G034082P02LogY ^ 2)) = q11EdgeS001G034082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P02LogY ^ 2) 5 q11EdgeS001G034082P02LogP5 q11EdgeS001G034082P02LogP6 q11EdgeS001G034082P02LogP5_exact hBridge19
def q11EdgeS001G034082P02LogPositive : QI := ⟨((1414397711867 : Rat) / 1099511627776), ((1414397711869 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G034082P02LogPositive_exact : logPos q11EdgeS001G034082P02LogArgument q11EdgeS001G034082P02LogK = q11EdgeS001G034082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G034082P02LogArgument q11EdgeS001G034082P02LogK q11EdgeS001G034082P02LogDown q11EdgeS001G034082P02LogUp q11EdgeS001G034082P02LogY q11EdgeS001G034082P02LogH0 q11EdgeS001G034082P02LogP6 q11EdgeS001G034082P02LogPositive
    q11EdgeS001G034082P02LogDown_exact q11EdgeS001G034082P02LogUp_exact q11EdgeS001G034082P02LogY_exact q11EdgeS001G034082P02LogH0_exact q11EdgeS001G034082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P02LogDown = N3.frac (497485827579) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G034082P02LogUp = N3.frac (994971655159) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G034082P02LogY = N3.frac (-52269986309) (1047241641467) := rfl
  have hBridge7 : q11EdgeS001G034082P02LogH0 = N3.frac (786023003811719446411132808611003844963965548040191429163460753506501931555090938609325019335599716230782929275640373990036) (785369852562292910568430923700822366576600858372669484218650559327907302472349542694309511199405252762400563597863869627255) := rfl
  have hBridge8 : q11EdgeS001G034082P02LogP6 = N3.frac (415938035342652976412908242746580840526612774789113180189104619300386098556468823226290178168286224465731090093376798049913356881) (1740054427347650510735427497080769930916612051204591053971736144038674572370756997480319525155770761858686855113959077455579340280650674508218961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (497485827579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 497485827578 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G034082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1047241641467 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047241641466 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-52269986309 : Int) * 1 < (0 : Int) * 1047241641467 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52269986308 rfl
  have hBridge16 : q11EdgeS001G034082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G034082P02LogY) = N3.frac (52269986309) (1047241641467) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-52269986309) (1047241641467))
  have hInt18 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (785369852562292910568430923700822366576600858372669484218650559327907302472349542694309511199405252762400563597863869627255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (822472013556031403532940632567052249591467080315475581063799863686235311743159402471375490308615576857038402361592886123259011641383085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-52269986309 : Int) * (786023003811719446411132808611003844963965548040191429163460753506501931555090938609325019335599716230782929275640373990036 : Int) * (822472013556031403532940632567052249591467080315475581063799863686235311743159402471375490308615576857038402361592886123259011641383085 : Int) = (-41085411647797630277658971091277888283012837794408487784113236908843679704866658440359378260402957443687308797588637635666821422417124 : Int) * 1047241641467 * 785369852562292910568430923700822366576600858372669484218650559327907302472349542694309511199405252762400563597863869627255 := rfl
  have hBridge22 : (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogH0) = N3.frac (-41085411647797630277658971091277888283012837794408487784113236908843679704866658440359378260402957443687308797588637635666821422417124) (822472013556031403532940632567052249591467080315475581063799863686235311743159402471375490308615576857038402361592886123259011641383085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (822472013556031403532940632567052249591467080315475581063799863686235311743159402471375490308615576857038402361592886123259011641383085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (822472013556031403532940632567052249591467080315475581063799863686235311743159402471375490308615576857038402361592886123259011641383085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-41085411647797630277658971091277888283012837794408487784113236908843679704866658440359378260402957443687308797588637635666821422417124 : Int) * (822472013556031403532940632567052249591467080315475581063799863686235311743159402471375490308615576857038402361592886123259011641383085 : Int) = (-82170823295595260555317942182555776566025675588816975568226473817687359409733316880718756520805914887374617595177275271333642844834248 : Int) * 1 * 822472013556031403532940632567052249591467080315475581063799863686235311743159402471375490308615576857038402361592886123259011641383085 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogH0)) = N3.frac (-82170823295595260555317942182555776566025675588816975568226473817687359409733316880718756520805914887374617595177275271333642844834248) (822472013556031403532940632567052249591467080315475581063799863686235311743159402471375490308615576857038402361592886123259011641383085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1740054427347650510735427497080769930916612051204591053971736144038674572370756997480319525155770761858686855113959077455579340280650674508218961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1822257454737474215928409997392832853133288996401929790007824549306874705900585843750666202551779371516456378042678507619645902092961564830807957700293255787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52269986309 : Int) * (415938035342652976412908242746580840526612774789113180189104619300386098556468823226290178168286224465731090093376798049913356881 : Int) * (1822257454737474215928409997392832853133288996401929790007824549306874705900585843750666202551779371516456378042678507619645902092961564830807957700293255787 : Int) = (21741075412752829200840813779237029090887762088371446290735948481799838529960550053423528821717491650817064918856450765647229062806100942229 : Int) * 1047241641467 * 1740054427347650510735427497080769930916612051204591053971736144038674572370756997480319525155770761858686855113959077455579340280650674508218961 := rfl
  have hBridge32 : ((-q11EdgeS001G034082P02LogY) * q11EdgeS001G034082P02LogP6) = N3.frac (21741075412752829200840813779237029090887762088371446290735948481799838529960550053423528821717491650817064918856450765647229062806100942229) (1822257454737474215928409997392832853133288996401929790007824549306874705900585843750666202551779371516456378042678507619645902092961564830807957700293255787) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1047241641467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-52269986309 : Int) * (-52269986309 : Int) * (1096715055622496573912089 : Int) = (2732151468743047443481 : Int) * 1047241641467 * 1047241641467 := rfl
  have hBridge37 : (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) = N3.frac (2732151468743047443481) (1096715055622496573912089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G034082P02LogY ^ 2) = (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogY) := pow_two q11EdgeS001G034082P02LogY
  have hBridge39 : (q11EdgeS001G034082P02LogY ^ 2) = N3.frac (2732151468743047443481) (1096715055622496573912089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1096715055622496573912089 - (2732151468743047443481 : Int) * 1) * (1096715055622496573912089 : Int) = (1093982904153753526468608 : Int) * 1 * 1096715055622496573912089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G034082P02LogY ^ 2)) = N3.frac (1093982904153753526468608) (1096715055622496573912089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1822257454737474215928409997392832853133288996401929790007824549306874705900585843750666202551779371516456378042678507619645902092961564830807957700293255787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1096715055622496573912089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1817717822172146614258866353664008157738232179577427385861113035713544024766363613371796883308300327207945178056341866964017940144321084315888274268187787264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1093982904153753526468608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (21741075412752829200840813779237029090887762088371446290735948481799838529960550053423528821717491650817064918856450765647229062806100942229 : Int) * 1096715055622496573912089 * (1817717822172146614258866353664008157738232179577427385861113035713544024766363613371796883308300327207945178056341866964017940144321084315888274268187787264 : Int) = (21741075412752829200840813779237029090887762088371446290735948481799838529960550053423528821717491650817064918856450765647229062806100942229 : Int) * 1822257454737474215928409997392832853133288996401929790007824549306874705900585843750666202551779371516456378042678507619645902092961564830807957700293255787 * (1093982904153753526468608 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G034082P02LogY) * q11EdgeS001G034082P02LogP6) / ((1 : Rat) - (q11EdgeS001G034082P02LogY ^ 2))) = N3.frac (21741075412752829200840813779237029090887762088371446290735948481799838529960550053423528821717491650817064918856450765647229062806100942229) (1817717822172146614258866353664008157738232179577427385861113035713544024766363613371796883308300327207945178056341866964017940144321084315888274268187787264) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1817717822172146614258866353664008157738232179577427385861113035713544024766363613371796883308300327207945178056341866964017940144321084315888274268187787264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (908858911086073307129433176832004078869116089788713692930556517856772012383181806685898441654150163603972589028170933482008970072160542157944137134093893632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (21741075412752829200840813779237029090887762088371446290735948481799838529960550053423528821717491650817064918856450765647229062806100942229 : Int) * (908858911086073307129433176832004078869116089788713692930556517856772012383181806685898441654150163603972589028170933482008970072160542157944137134093893632 : Int) = (21741075412752829200840813779237029090887762088371446290735948481799838529960550053423528821717491650817064918856450765647229062806100942229 : Int) * 1 * 1817717822172146614258866353664008157738232179577427385861113035713544024766363613371796883308300327207945178056341866964017940144321084315888274268187787264 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G034082P02LogY) * q11EdgeS001G034082P02LogP6) / ((1 : Rat) - (q11EdgeS001G034082P02LogY ^ 2)))) = N3.frac (21741075412752829200840813779237029090887762088371446290735948481799838529960550053423528821717491650817064918856450765647229062806100942229) (908858911086073307129433176832004078869116089788713692930556517856772012383181806685898441654150163603972589028170933482008970072160542157944137134093893632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G034082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G034082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G034082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G034082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((994971655159 : Int) * 549755813888 - (497485827579 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G034082P02LogUp - q11EdgeS001G034082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (994971655158 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (497485827579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (994971655158 : Int) = (1 : Int) * 1099511627776 * (497485827579 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G034082P02LogUp - q11EdgeS001G034082P02LogDown) / q11EdgeS001G034082P02LogDown) = N3.frac (1) (994971655158) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (822472013556031403532940632567052249591467080315475581063799863686235311743159402471375490308615576857038402361592886123259011641383085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (908858911086073307129433176832004078869116089788713692930556517856772012383181806685898441654150163603972589028170933482008970072160542157944137134093893632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (149961720329202095676356474177280673013404154815137759333541825446367382043224998103173242872934776994655477189648204024531480061906489456060782627125492449280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-82170823295595260555317942182555776566025675588816975568226473817687359409733316880718756520805914887374617595177275271333642844834248 : Int) * 908858911086073307129433176832004078869116089788713692930556517856772012383181806685898441654150163603972589028170933482008970072160542157944137134093893632 - (21741075412752829200840813779237029090887762088371446290735948481799838529960550053423528821717491650817064918856450765647229062806100942229 : Int) * 822472013556031403532940632567052249591467080315475581063799863686235311743159402471375490308615576857038402361592886123259011641383085) * (149961720329202095676356474177280673013404154815137759333541825446367382043224998103173242872934776994655477189648204024531480061906489456060782627125492449280 : Int) = (-14982245984270038154855775066608088490336679058808736934812468565513405173805393494365947639201147410734951237378304134456371281709639489436669399971744682249 : Int) * 822472013556031403532940632567052249591467080315475581063799863686235311743159402471375490308615576857038402361592886123259011641383085 * 908858911086073307129433176832004078869116089788713692930556517856772012383181806685898441654150163603972589028170933482008970072160542157944137134093893632 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082P02LogY) * q11EdgeS001G034082P02LogP6) / ((1 : Rat) - (q11EdgeS001G034082P02LogY ^ 2))))) = N3.frac (-14982245984270038154855775066608088490336679058808736934812468565513405173805393494365947639201147410734951237378304134456371281709639489436669399971744682249) (149961720329202095676356474177280673013404154815137759333541825446367382043224998103173242872934776994655477189648204024531480061906489456060782627125492449280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G034082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (149961720329202095676356474177280673013404154815137759333541825446367382043224998103173242872934776994655477189648204024531480061906489456060782627125492449280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14301464112205705230365416925170962621059813958658004697183783096920717434237003145520519530576207828012035101857014086201808935347222276311949026787328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-14982245984270038154855775066608088490336679058808736934812468565513405173805393494365947639201147410734951237378304134456371281709639489436669399971744682249 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 149961720329202095676356474177280673013404154815137759333541825446367382043224998103173242872934776994655477189648204024531480061906489456060782627125492449280) * (14301464112205705230365416925170962621059813958658004697183783096920717434237003145520519530576207828012035101857014086201808935347222276311949026787328000000000000000000000 : Int) = (18397220734781350532754799228981616620438280018451000591772583870495843253406245550229412033206910107125777661514679007475244479594519254144883392332717363416707427444569927 : Int) * 149961720329202095676356474177280673013404154815137759333541825446367382043224998103173242872934776994655477189648204024531480061906489456060782627125492449280 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082P02LogY) * q11EdgeS001G034082P02LogP6) / ((1 : Rat) - (q11EdgeS001G034082P02LogY ^ 2))))) + ((q11EdgeS001G034082P02LogK : Rat) * L2.lo)) = N3.frac (18397220734781350532754799228981616620438280018451000591772583870495843253406245550229412033206910107125777661514679007475244479594519254144883392332717363416707427444569927) (14301464112205705230365416925170962621059813958658004697183783096920717434237003145520519530576207828012035101857014086201808935347222276311949026787328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (822472013556031403532940632567052249591467080315475581063799863686235311743159402471375490308615576857038402361592886123259011641383085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (908858911086073307129433176832004078869116089788713692930556517856772012383181806685898441654150163603972589028170933482008970072160542157944137134093893632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (149961720329202095676356474177280673013404154815137759333541825446367382043224998103173242872934776994655477189648204024531480061906489456060782627125492449280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-82170823295595260555317942182555776566025675588816975568226473817687359409733316880718756520805914887374617595177275271333642844834248 : Int) * 908858911086073307129433176832004078869116089788713692930556517856772012383181806685898441654150163603972589028170933482008970072160542157944137134093893632 + (21741075412752829200840813779237029090887762088371446290735948481799838529960550053423528821717491650817064918856450765647229062806100942229 : Int) * 822472013556031403532940632567052249591467080315475581063799863686235311743159402471375490308615576857038402361592886123259011641383085) * (149961720329202095676356474177280673013404154815137759333541825446367382043224998103173242872934776994655477189648204024531480061906489456060782627125492449280 : Int) = (-14982245984270030980300888858174452212868131910589136941850979402936129230942394500419232752219629780970440070606059364824948059080886825851078673958433746679 : Int) * 822472013556031403532940632567052249591467080315475581063799863686235311743159402471375490308615576857038402361592886123259011641383085 * 908858911086073307129433176832004078869116089788713692930556517856772012383181806685898441654150163603972589028170933482008970072160542157944137134093893632 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P02LogY) * q11EdgeS001G034082P02LogP6) / ((1 : Rat) - (q11EdgeS001G034082P02LogY ^ 2))))) = N3.frac (-14982245984270030980300888858174452212868131910589136941850979402936129230942394500419232752219629780970440070606059364824948059080886825851078673958433746679) (149961720329202095676356474177280673013404154815137759333541825446367382043224998103173242872934776994655477189648204024531480061906489456060782627125492449280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (149961720329202095676356474177280673013404154815137759333541825446367382043224998103173242872934776994655477189648204024531480061906489456060782627125492449280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (994971655158 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (149961720329202095676356474177280673013404154815137759333541825446367382043224998103173242872934776994655477189648204024531480061906489456060782627125492449280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-14982245984270030980300888858174452212868131910589136941850979402936129230942394500419232752219629780970440070606059364824948059080886825851078673958433746679 : Int) * 994971655158 + (1 : Int) * 149961720329202095676356474177280673013404154815137759333541825446367382043224998103173242872934776994655477189648204024531480061906489456060782627125492449280) * (149961720329202095676356474177280673013404154815137759333541825446367382043224998103173242872934776994655477189648204024531480061906489456060782627125492449280 : Int) = (-14982245984119311389896689453727605967509836787853410841771381622312956225970804583862550751778906183871284066354874110187758486286619106173765665733043318519 : Int) * 149961720329202095676356474177280673013404154815137759333541825446367382043224998103173242872934776994655477189648204024531480061906489456060782627125492449280 * 994971655158 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P02LogY) * q11EdgeS001G034082P02LogP6) / ((1 : Rat) - (q11EdgeS001G034082P02LogY ^ 2))))) + ((q11EdgeS001G034082P02LogUp - q11EdgeS001G034082P02LogDown) / q11EdgeS001G034082P02LogDown)) = N3.frac (-14982245984119311389896689453727605967509836787853410841771381622312956225970804583862550751778906183871284066354874110187758486286619106173765665733043318519) (149961720329202095676356474177280673013404154815137759333541825446367382043224998103173242872934776994655477189648204024531480061906489456060782627125492449280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G034082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (149961720329202095676356474177280673013404154815137759333541825446367382043224998103173242872934776994655477189648204024531480061906489456060782627125492449280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14301464112205705230365416925170962621059813958658004697183783096920717434237003145520519530576207828012035101857014086201808935347222276311949026787328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-14982245984119311389896689453727605967509836787853410841771381622312956225970804583862550751778906183871284066354874110187758486286619106173765665733043318519 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 149961720329202095676356474177280673013404154815137759333541825446367382043224998103173242872934776994655477189648204024531480061906489456060782627125492449280) * (14301464112205705230365416925170962621059813958658004697183783096920717434237003145520519530576207828012035101857014086201808935347222276311949026787328000000000000000000000 : Int) = (18397220734795724957237050306017414379892964773710503712106054715988275319990038480965584866793478102489968111874910366790918665328535366597577969965861202551126064267675833 : Int) * 149961720329202095676356474177280673013404154815137759333541825446367382043224998103173242872934776994655477189648204024531480061906489456060782627125492449280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P02LogY) * q11EdgeS001G034082P02LogP6) / ((1 : Rat) - (q11EdgeS001G034082P02LogY ^ 2))))) + ((q11EdgeS001G034082P02LogUp - q11EdgeS001G034082P02LogDown) / q11EdgeS001G034082P02LogDown)) + ((q11EdgeS001G034082P02LogK : Rat) * L2.hi)) = N3.frac (18397220734795724957237050306017414379892964773710503712106054715988275319990038480965584866793478102489968111874910366790918665328535366597577969965861202551126064267675833) (14301464112205705230365416925170962621059813958658004697183783096920717434237003145520519530576207828012035101857014086201808935347222276311949026787328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14301464112205705230365416925170962621059813958658004697183783096920717434237003145520519530576207828012035101857014086201808935347222276311949026787328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1414397711867 : Int) * 14301464112205705230365416925170962621059813958658004697183783096920717434237003145520519530576207828012035101857014086201808935347222276311949026787328000000000000000000000 ≤ (18397220734781350532754799228981616620438280018451000591772583870495843253406245550229412033206910107125777661514679007475244479594519254144883392332717363416707427444569927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2055479464954278484362756101283363958165797075331933594873163301576405529993140118658201287094017977216459098615674831101356803142234646320692800821560543928496448027492352 rfl
  have hInt115 : (18397220734781350532754799228981616620438280018451000591772583870495843253406245550229412033206910107125777661514679007475244479594519254144883392332717363416707427444569927 : Int) * 1099511627776 < ((1414397711867 : Int)+1) * 14301464112205705230365416925170962621059813958658004697183783096920717434237003145520519530576207828012035101857014086201808935347222276311949026787328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12245984647251426746002660823887598662894016883326071102310619795344311904243863026862318243482189850795576003241339255100452132204987629991256225965767456071503551972507647 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082P02LogY) * q11EdgeS001G034082P02LogP6) / ((1 : Rat) - (q11EdgeS001G034082P02LogY ^ 2))))) + ((q11EdgeS001G034082P02LogK : Rat) * L2.lo))) = N3.frac (1414397711867) 1099511627776 := root129_rdn_cert (1414397711867 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14301464112205705230365416925170962621059813958658004697183783096920717434237003145520519530576207828012035101857014086201808935347222276311949026787328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1414397711869 : Int)-1) * 14301464112205705230365416925170962621059813958658004697183783096920717434237003145520519530576207828012035101857014086201808935347222276311949026787328000000000000000000000 < (18397220734795724957237050306017414379892964773710503712106054715988275319990038480965584866793478102489968111874910366790918665328535366597577969965861202551126064267675833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3558862213571640986356506696866530701414436247479662160912354023301468869607151234375422548704074165256931453896726132170961044468691220795527709064758784732644522126737407 rfl
  have hInt119 : (18397220734795724957237050306017414379892964773710503712106054715988275319990038480965584866793478102489968111874910366790918665328535366597577969965861202551126064267675833 : Int) * 1099511627776 ≤ (1414397711869 : Int) * 14301464112205705230365416925170962621059813958658004697183783096920717434237003145520519530576207828012035101857014086201808935347222276311949026787328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10742601898634064244008910228304431919645377711178342536271429073619248564629851911145096981872133662755103647960287954030847890878531055516421317722569215267355477873262592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P02LogY) * q11EdgeS001G034082P02LogP6) / ((1 : Rat) - (q11EdgeS001G034082P02LogY ^ 2))))) + ((q11EdgeS001G034082P02LogUp - q11EdgeS001G034082P02LogDown) / q11EdgeS001G034082P02LogDown)) + ((q11EdgeS001G034082P02LogK : Rat) * L2.hi))) = N3.frac (1414397711869) 1099511627776 := root129_rup_cert (1414397711869 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G034082P02LogPositive.lo = N3.frac (1414397711867) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G034082P02LogPositive.hi = N3.frac (1414397711869) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1414397711867 : Int) * 1099511627776 = (1414397711867 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082P02LogY) * q11EdgeS001G034082P02LogP6) / ((1 : Rat) - (q11EdgeS001G034082P02LogY ^ 2))))) + ((q11EdgeS001G034082P02LogK : Rat) * L2.lo))) = q11EdgeS001G034082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1414397711869 : Int) * 1099511627776 = (1414397711869 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G034082P02LogY * q11EdgeS001G034082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P02LogY) * q11EdgeS001G034082P02LogP6) / ((1 : Rat) - (q11EdgeS001G034082P02LogY ^ 2))))) + ((q11EdgeS001G034082P02LogUp - q11EdgeS001G034082P02LogDown) / q11EdgeS001G034082P02LogDown)) + ((q11EdgeS001G034082P02LogK : Rat) * L2.hi))) = q11EdgeS001G034082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G034082P02LogValue : QI := ⟨((1414397711867 : Rat) / 1099511627776), ((1414397711869 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G034082P02LogValue_exact : logI q11EdgeS001G034082P02LogArgument = q11EdgeS001G034082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G034082P02LogArgument q11EdgeS001G034082P02LogK q11EdgeS001G034082P02LogPositive q11EdgeS001G034082P02LogValue q11EdgeS001G034082P02LogK_exact q11EdgeS001G034082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P02LogArgument = N3.frac (145736525904986932748721619481180037458041) (40262203449071947362832730078226025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40262203449071947362832730078226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40262203449071947362832730078226024999999 rfl
  have hInt7 : (0 : Int) * 40262203449071947362832730078226025000000 < (145736525904986932748721619481180037458041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145736525904986932748721619481180037458040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G034082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082P02LogPositive.lo = N3.frac (1414397711867) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G034082P02LogPositive.hi = N3.frac (1414397711869) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G034082P02LogValue.lo = N3.frac (1414397711867) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G034082P02LogValue.hi = N3.frac (1414397711869) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1414397711867 : Int) * 1099511627776 = (1414397711867 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G034082P02LogPositive.lo = q11EdgeS001G034082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1414397711869 : Int) * 1099511627776 = (1414397711869 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G034082P02LogPositive.hi = q11EdgeS001G034082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G034082P02AtanMagnitude : Rat := ((380854484477246653429 : Rat) / 26198999190000000000)
def q11EdgeS001G034082P02AtanReduced : Rat := ((26198999190000000000 : Rat) / 380854484477246653429)
def q11EdgeS001G034082P02AtanRatio : Rat := ((26198999190000000000 : Rat) / 380854484477246653429)
def q11EdgeS001G034082P02AtanDown : Rat := ((9454432539 : Rat) / 137438953472)
def q11EdgeS001G034082P02AtanUp : Rat := ((75635460313 : Rat) / 1099511627776)
def q11EdgeS001G034082P02AtanIndex : Nat := 0
theorem q11EdgeS001G034082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G034082P02AtanArgument = q11EdgeS001G034082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G034082P02AtanArgument = N3.frac (380854484477246653429) (26198999190000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt5 : (0 : Int) * 26198999190000000000 ≤ (380854484477246653429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380854484477246653429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G034082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G034082P02AtanMagnitude = N3.frac (380854484477246653429) (26198999190000000000) := rfl
  have hInt8 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (380854484477246653429 : Int) * 26198999190000000000 = (380854484477246653429 : Int) * 26198999190000000000 := rfl
  have hBridge11 : q11EdgeS001G034082P02AtanArgument = q11EdgeS001G034082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G034082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G034082P02AtanMagnitude = q11EdgeS001G034082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G034082P02AtanMagnitude = N3.frac (380854484477246653429) (26198999190000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt5 : (1 : Int) * 26198999190000000000 < (380854484477246653429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354655485287246653428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G034082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (26198999190000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (380854484477246653429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (380854484477246653429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 26198999190000000000 * (380854484477246653429 : Int) = (26198999190000000000 : Int) * 1 * (380854484477246653429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G034082P02AtanMagnitude) = N3.frac (26198999190000000000) (380854484477246653429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G034082P02AtanReduced = N3.frac (26198999190000000000) (380854484477246653429) := rfl
  have hInt14 : (380854484477246653429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (380854484477246653429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (26198999190000000000 : Int) * 380854484477246653429 = (26198999190000000000 : Int) * 380854484477246653429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G034082P02AtanMagnitude) = q11EdgeS001G034082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G034082P02AtanIndex_exact : atIdx q11EdgeS001G034082P02AtanReduced = q11EdgeS001G034082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G034082P02AtanReduced = N3.frac (26198999190000000000) (380854484477246653429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (380854484477246653429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380854484477246653428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (26198999190000000000 : Int) * 8 < (1 : Int) * 380854484477246653429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171262490957246653428 rfl
  have hBridge13 : q11EdgeS001G034082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G034082P02AtanIndex]
theorem q11EdgeS001G034082P02AtanRatio_exact : (q11EdgeS001G034082P02AtanReduced - (q11EdgeS001G034082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G034082P02AtanReduced * ((q11EdgeS001G034082P02AtanIndex : Rat) / 4)) = q11EdgeS001G034082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G034082P02AtanReduced = N3.frac (26198999190000000000) (380854484477246653429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G034082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G034082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G034082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G034082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (380854484477246653429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (380854484477246653429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((26198999190000000000 : Int) * 1 - (0 : Int) * 380854484477246653429) * (380854484477246653429 : Int) = (26198999190000000000 : Int) * 380854484477246653429 * 1 := rfl
  have hBridge16 : (q11EdgeS001G034082P02AtanReduced - ((q11EdgeS001G034082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (26198999190000000000) (380854484477246653429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (380854484477246653429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26198999190000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 380854484477246653429 * 1 := rfl
  have hBridge22 : (q11EdgeS001G034082P02AtanReduced * ((q11EdgeS001G034082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G034082P02AtanReduced * ((q11EdgeS001G034082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (380854484477246653429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (380854484477246653429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (26198999190000000000 : Int) * 1 * (380854484477246653429 : Int) = (26198999190000000000 : Int) * 380854484477246653429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082P02AtanReduced - ((q11EdgeS001G034082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082P02AtanReduced * ((q11EdgeS001G034082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (26198999190000000000) (380854484477246653429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G034082P02AtanRatio = N3.frac (26198999190000000000) (380854484477246653429) := rfl
  have hInt35 : (380854484477246653429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (380854484477246653429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (26198999190000000000 : Int) * 380854484477246653429 = (26198999190000000000 : Int) * 380854484477246653429 := rfl
  have hBridge38 : ((q11EdgeS001G034082P02AtanReduced - ((q11EdgeS001G034082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082P02AtanReduced * ((q11EdgeS001G034082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G034082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G034082P02AtanDown_exact : rdn q11EdgeS001G034082P02AtanRatio = q11EdgeS001G034082P02AtanDown := by
  have hBridge1 : q11EdgeS001G034082P02AtanRatio = N3.frac (26198999190000000000) (380854484477246653429) := rfl
  have hInt2 : 0 < (380854484477246653429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (75635460312 : Int) * 380854484477246653429 ≤ (26198999190000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172996178976051790152 rfl
  have hInt4 : (26198999190000000000 : Int) * 1099511627776 < ((75635460312 : Int)+1) * 380854484477246653429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207858305501194863276 rfl
  have hBridge5 : (rdn q11EdgeS001G034082P02AtanRatio) = N3.frac (75635460312) 1099511627776 := root129_rdn_cert (75635460312 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082P02AtanDown = N3.frac (9454432539) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75635460312 : Int) * 137438953472 = (9454432539 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G034082P02AtanRatio) = q11EdgeS001G034082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G034082P02AtanUp_exact : rup q11EdgeS001G034082P02AtanRatio = q11EdgeS001G034082P02AtanUp := by
  have hBridge1 : q11EdgeS001G034082P02AtanRatio = N3.frac (26198999190000000000) (380854484477246653429) := rfl
  have hInt2 : 0 < (380854484477246653429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((75635460313 : Int)-1) * 380854484477246653429 < (26198999190000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172996178976051790151 rfl
  have hInt4 : (26198999190000000000 : Int) * 1099511627776 ≤ (75635460313 : Int) * 380854484477246653429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207858305501194863277 rfl
  have hBridge5 : (rup q11EdgeS001G034082P02AtanRatio) = N3.frac (75635460313) 1099511627776 := root129_rup_cert (75635460313 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082P02AtanUp = N3.frac (75635460313) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75635460313 : Int) * 1099511627776 = (75635460313 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G034082P02AtanRatio) = q11EdgeS001G034082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G034082P02AtanH0 : Rat := ((924433102281988112964641793328818374793188622782310854367310989266963070266474268239974926822870587439842854106293 : Rat) / (385 * 2 ^ 370))
def q11EdgeS001G034082P02AtanH1 : Rat := ((48877478031372902522152539817727390229063703501810124035776024338090918813398410025253710921 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS001G034082P02AtanH2 : Rat := ((517231229324398067824753652281153656613650730328796495195164579413253 : Rat) / (385 * 2 ^ 222))
def q11EdgeS001G034082P02AtanH3 : Rat := ((3910541376389353079406866712217884158642313111 : Rat) / (77 * 2 ^ 148))
def q11EdgeS001G034082P02AtanH4 : Rat := ((206979648594553871523935 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G034082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082P02AtanP1 : Rat := ((89386294634501986521 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G034082P02AtanP2 : Rat := ((7989909668485998624093057247095265683441 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G034082P02AtanP3 : Rat := ((714188419730345564674488175909205619634289790731595234898761 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G034082P02AtanP4 : Rat := ((63838656510566040434787826323108201166399460704546440503846261444295480821600481 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G034082P02AtanP5 : Rat := ((5706300959924224569505755153372375020430613963285382361588104812250649499175555309815776401109116601 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G034082P02AtanP6 : Rat := ((510065098876928249850474563813275889011471849229754914223584711719358185560855788735837671029221159626953285017919335121 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G034082P02AtanH6_exact : hsum (-q11EdgeS001G034082P02AtanDown ^ 2) 6 0 = q11EdgeS001G034082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G034082P02AtanDown = N3.frac (9454432539) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9454432539 : Int) * (9454432539 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (89386294634501986521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P02AtanDown ^ 2) = (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) := pow_two q11EdgeS001G034082P02AtanDown
  have hBridge8 : (q11EdgeS001G034082P02AtanDown ^ 2) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P02AtanDown ^ 2)) = N3.frac (-89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G034082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G034082P02AtanH5_exact : hsum (-q11EdgeS001G034082P02AtanDown ^ 2) 5 1 = q11EdgeS001G034082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G034082P02AtanDown = N3.frac (9454432539) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9454432539 : Int) * (9454432539 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (89386294634501986521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P02AtanDown ^ 2) = (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) := pow_two q11EdgeS001G034082P02AtanDown
  have hBridge8 : (q11EdgeS001G034082P02AtanDown ^ 2) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P02AtanDown ^ 2)) = N3.frac (-89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-89386294634501986521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P02AtanDown ^ 2)) * q11EdgeS001G034082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082P02AtanDown ^ 2)) * q11EdgeS001G034082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082P02AtanDown ^ 2)) * q11EdgeS001G034082P02AtanH6)) = q11EdgeS001G034082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P02AtanDown ^ 2) 5 0 q11EdgeS001G034082P02AtanH6 q11EdgeS001G034082P02AtanH5 q11EdgeS001G034082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_82771cdbeb423e72 : q11EdgeS001G034082P02AtanH4 = N3.frac (206979648594553871523935) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G034082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P02AtanH4_exact : hsum (-q11EdgeS001G034082P02AtanDown ^ 2) 4 2 = q11EdgeS001G034082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G034082P02AtanDown = N3.frac (9454432539) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9454432539 : Int) * (9454432539 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (89386294634501986521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P02AtanDown ^ 2) = (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) := pow_two q11EdgeS001G034082P02AtanDown
  have hBridge8 : (q11EdgeS001G034082P02AtanDown ^ 2) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P02AtanDown ^ 2)) = N3.frac (-89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P02AtanH4 = N3.frac (206979648594553871523935) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_82771cdbeb423e72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-89386294634501986521 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-89386294634501986521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P02AtanDown ^ 2)) * q11EdgeS001G034082P02AtanH5) = N3.frac (-89386294634501986521) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-89386294634501986521 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206979648594553871523935 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082P02AtanDown ^ 2)) * q11EdgeS001G034082P02AtanH5)) = N3.frac (206979648594553871523935) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206979648594553871523935 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206979648594553871523935 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082P02AtanDown ^ 2)) * q11EdgeS001G034082P02AtanH5)) = q11EdgeS001G034082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P02AtanDown ^ 2) 4 1 q11EdgeS001G034082P02AtanH5 q11EdgeS001G034082P02AtanH4 q11EdgeS001G034082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_72fa1838a156fe28 : q11EdgeS001G034082P02AtanH3 = N3.frac (3910541376389353079406866712217884158642313111) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G034082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P02AtanH3_exact : hsum (-q11EdgeS001G034082P02AtanDown ^ 2) 3 3 = q11EdgeS001G034082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G034082P02AtanDown = N3.frac (9454432539) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9454432539 : Int) * (9454432539 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (89386294634501986521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P02AtanDown ^ 2) = (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) := pow_two q11EdgeS001G034082P02AtanDown
  have hBridge8 : (q11EdgeS001G034082P02AtanDown ^ 2) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P02AtanDown ^ 2)) = N3.frac (-89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P02AtanH3 = N3.frac (3910541376389353079406866712217884158642313111) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_72fa1838a156fe28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P02AtanH4 = N3.frac (206979648594553871523935) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_82771cdbeb423e72
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-89386294634501986521 : Int) * (206979648594553871523935 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-2055682650290941929059957681175352344320015 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P02AtanDown ^ 2)) * q11EdgeS001G034082P02AtanH4) = N3.frac (-2055682650290941929059957681175352344320015) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-2055682650290941929059957681175352344320015 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3910541376389353079406866712217884158642313111 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082P02AtanDown ^ 2)) * q11EdgeS001G034082P02AtanH4)) = N3.frac (3910541376389353079406866712217884158642313111) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3910541376389353079406866712217884158642313111 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3910541376389353079406866712217884158642313111 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082P02AtanDown ^ 2)) * q11EdgeS001G034082P02AtanH4)) = q11EdgeS001G034082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P02AtanDown ^ 2) 3 2 q11EdgeS001G034082P02AtanH4 q11EdgeS001G034082P02AtanH3 q11EdgeS001G034082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4965fa3b128a9b55 : q11EdgeS001G034082P02AtanH2 = N3.frac (517231229324398067824753652281153656613650730328796495195164579413253) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G034082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P02AtanH2_exact : hsum (-q11EdgeS001G034082P02AtanDown ^ 2) 2 4 = q11EdgeS001G034082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G034082P02AtanDown = N3.frac (9454432539) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9454432539 : Int) * (9454432539 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (89386294634501986521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P02AtanDown ^ 2) = (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) := pow_two q11EdgeS001G034082P02AtanDown
  have hBridge8 : (q11EdgeS001G034082P02AtanDown ^ 2) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P02AtanDown ^ 2)) = N3.frac (-89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P02AtanH2 = N3.frac (517231229324398067824753652281153656613650730328796495195164579413253) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4965fa3b128a9b55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P02AtanH3 = N3.frac (3910541376389353079406866712217884158642313111) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_72fa1838a156fe28
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-89386294634501986521 : Int) * (3910541376389353079406866712217884158642313111 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-349548803650349644517277628794846770772859961021905013215983576831 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P02AtanDown ^ 2)) * q11EdgeS001G034082P02AtanH3) = N3.frac (-349548803650349644517277628794846770772859961021905013215983576831) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-349548803650349644517277628794846770772859961021905013215983576831 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (517231229324398067824753652281153656613650730328796495195164579413253 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082P02AtanDown ^ 2)) * q11EdgeS001G034082P02AtanH3)) = N3.frac (517231229324398067824753652281153656613650730328796495195164579413253) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (517231229324398067824753652281153656613650730328796495195164579413253 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (517231229324398067824753652281153656613650730328796495195164579413253 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082P02AtanDown ^ 2)) * q11EdgeS001G034082P02AtanH3)) = q11EdgeS001G034082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P02AtanDown ^ 2) 2 3 q11EdgeS001G034082P02AtanH3 q11EdgeS001G034082P02AtanH2 q11EdgeS001G034082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cab5f294c5291c5c : q11EdgeS001G034082P02AtanH1 = N3.frac (48877478031372902522152539817727390229063703501810124035776024338090918813398410025253710921) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G034082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P02AtanH1_exact : hsum (-q11EdgeS001G034082P02AtanDown ^ 2) 1 5 = q11EdgeS001G034082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G034082P02AtanDown = N3.frac (9454432539) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9454432539 : Int) * (9454432539 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (89386294634501986521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P02AtanDown ^ 2) = (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) := pow_two q11EdgeS001G034082P02AtanDown
  have hBridge8 : (q11EdgeS001G034082P02AtanDown ^ 2) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P02AtanDown ^ 2)) = N3.frac (-89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P02AtanH1 = N3.frac (48877478031372902522152539817727390229063703501810124035776024338090918813398410025253710921) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_cab5f294c5291c5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P02AtanH2 = N3.frac (517231229324398067824753652281153656613650730328796495195164579413253) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4965fa3b128a9b55
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-89386294634501986521 : Int) * (517231229324398067824753652281153656613650730328796495195164579413253 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-46233383058556309560644853207757257079084906925488998385368408166293737385626489094762813 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P02AtanDown ^ 2)) * q11EdgeS001G034082P02AtanH2) = N3.frac (-46233383058556309560644853207757257079084906925488998385368408166293737385626489094762813) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-46233383058556309560644853207757257079084906925488998385368408166293737385626489094762813 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48877478031372902522152539817727390229063703501810124035776024338090918813398410025253710921 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082P02AtanDown ^ 2)) * q11EdgeS001G034082P02AtanH2)) = N3.frac (48877478031372902522152539817727390229063703501810124035776024338090918813398410025253710921) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48877478031372902522152539817727390229063703501810124035776024338090918813398410025253710921 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48877478031372902522152539817727390229063703501810124035776024338090918813398410025253710921 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082P02AtanDown ^ 2)) * q11EdgeS001G034082P02AtanH2)) = q11EdgeS001G034082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P02AtanDown ^ 2) 1 4 q11EdgeS001G034082P02AtanH2 q11EdgeS001G034082P02AtanH1 q11EdgeS001G034082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2e73e3c26a13932e : q11EdgeS001G034082P02AtanH0 = N3.frac (924433102281988112964641793328818374793188622782310854367310989266963070266474268239974926822870587439842854106293) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G034082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P02AtanH0_exact : hsum (-q11EdgeS001G034082P02AtanDown ^ 2) 0 6 = q11EdgeS001G034082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G034082P02AtanDown = N3.frac (9454432539) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9454432539 : Int) * (9454432539 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (89386294634501986521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P02AtanDown ^ 2) = (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) := pow_two q11EdgeS001G034082P02AtanDown
  have hBridge8 : (q11EdgeS001G034082P02AtanDown ^ 2) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P02AtanDown ^ 2)) = N3.frac (-89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P02AtanH0 = N3.frac (924433102281988112964641793328818374793188622782310854367310989266963070266474268239974926822870587439842854106293) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2e73e3c26a13932e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P02AtanH1 = N3.frac (48877478031372902522152539817727390229063703501810124035776024338090918813398410025253710921) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_cab5f294c5291c5c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-89386294634501986521 : Int) * (48877478031372902522152539817727390229063703501810124035776024338090918813398410025253710921 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-1456325550767898798507037149409854879400465299305171460331403349895015794708964511153766300340626043467190831947 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P02AtanDown ^ 2)) * q11EdgeS001G034082P02AtanH1) = N3.frac (-1456325550767898798507037149409854879400465299305171460331403349895015794708964511153766300340626043467190831947) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-1456325550767898798507037149409854879400465299305171460331403349895015794708964511153766300340626043467190831947 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (924433102281988112964641793328818374793188622782310854367310989266963070266474268239974926822870587439842854106293 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082P02AtanDown ^ 2)) * q11EdgeS001G034082P02AtanH1)) = N3.frac (924433102281988112964641793328818374793188622782310854367310989266963070266474268239974926822870587439842854106293) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (924433102281988112964641793328818374793188622782310854367310989266963070266474268239974926822870587439842854106293 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (924433102281988112964641793328818374793188622782310854367310989266963070266474268239974926822870587439842854106293 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082P02AtanDown ^ 2)) * q11EdgeS001G034082P02AtanH1)) = q11EdgeS001G034082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P02AtanDown ^ 2) 0 5 q11EdgeS001G034082P02AtanH1 q11EdgeS001G034082P02AtanH0 q11EdgeS001G034082P02AtanH1_exact hBridge33
theorem q11EdgeS001G034082P02AtanP0_exact : (q11EdgeS001G034082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G034082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G034082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1d72174ab5887014 : q11EdgeS001G034082P02AtanP1 = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G034082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P02AtanP1_exact : (q11EdgeS001G034082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G034082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G034082P02AtanP1 = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1d72174ab5887014
  have hBridge2 : q11EdgeS001G034082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082P02AtanDown = N3.frac (9454432539) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9454432539 : Int) * (9454432539 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (89386294634501986521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P02AtanDown ^ 2) = (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) := pow_two q11EdgeS001G034082P02AtanDown
  have hBridge10 : (q11EdgeS001G034082P02AtanDown ^ 2) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (89386294634501986521 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (89386294634501986521 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P02AtanP0 * (q11EdgeS001G034082P02AtanDown ^ 2)) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89386294634501986521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (89386294634501986521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P02AtanP0 * (q11EdgeS001G034082P02AtanDown ^ 2)) = q11EdgeS001G034082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P02AtanDown ^ 2) 0 q11EdgeS001G034082P02AtanP0 q11EdgeS001G034082P02AtanP1 q11EdgeS001G034082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7f98ecdc671588f2 : q11EdgeS001G034082P02AtanP2 = N3.frac (7989909668485998624093057247095265683441) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G034082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P02AtanP2_exact : (q11EdgeS001G034082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G034082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G034082P02AtanP2 = N3.frac (7989909668485998624093057247095265683441) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7f98ecdc671588f2
  have hBridge2 : q11EdgeS001G034082P02AtanP1 = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1d72174ab5887014
  have hBridge3 : q11EdgeS001G034082P02AtanDown = N3.frac (9454432539) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9454432539 : Int) * (9454432539 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (89386294634501986521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P02AtanDown ^ 2) = (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) := pow_two q11EdgeS001G034082P02AtanDown
  have hBridge10 : (q11EdgeS001G034082P02AtanDown ^ 2) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89386294634501986521 : Int) * (89386294634501986521 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (7989909668485998624093057247095265683441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P02AtanP1 * (q11EdgeS001G034082P02AtanDown ^ 2)) = N3.frac (7989909668485998624093057247095265683441) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7989909668485998624093057247095265683441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (7989909668485998624093057247095265683441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P02AtanP1 * (q11EdgeS001G034082P02AtanDown ^ 2)) = q11EdgeS001G034082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P02AtanDown ^ 2) 1 q11EdgeS001G034082P02AtanP1 q11EdgeS001G034082P02AtanP2 q11EdgeS001G034082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_744fb413e1983e0e : q11EdgeS001G034082P02AtanP3 = N3.frac (714188419730345564674488175909205619634289790731595234898761) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G034082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P02AtanP3_exact : (q11EdgeS001G034082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G034082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G034082P02AtanP3 = N3.frac (714188419730345564674488175909205619634289790731595234898761) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_744fb413e1983e0e
  have hBridge2 : q11EdgeS001G034082P02AtanP2 = N3.frac (7989909668485998624093057247095265683441) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7f98ecdc671588f2
  have hBridge3 : q11EdgeS001G034082P02AtanDown = N3.frac (9454432539) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9454432539 : Int) * (9454432539 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (89386294634501986521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P02AtanDown ^ 2) = (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) := pow_two q11EdgeS001G034082P02AtanDown
  have hBridge10 : (q11EdgeS001G034082P02AtanDown ^ 2) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7989909668485998624093057247095265683441 : Int) * (89386294634501986521 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (714188419730345564674488175909205619634289790731595234898761 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P02AtanP2 * (q11EdgeS001G034082P02AtanDown ^ 2)) = N3.frac (714188419730345564674488175909205619634289790731595234898761) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (714188419730345564674488175909205619634289790731595234898761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (714188419730345564674488175909205619634289790731595234898761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P02AtanP2 * (q11EdgeS001G034082P02AtanDown ^ 2)) = q11EdgeS001G034082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P02AtanDown ^ 2) 2 q11EdgeS001G034082P02AtanP2 q11EdgeS001G034082P02AtanP3 q11EdgeS001G034082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e1230053013fd040 : q11EdgeS001G034082P02AtanP4 = N3.frac (63838656510566040434787826323108201166399460704546440503846261444295480821600481) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G034082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P02AtanP4_exact : (q11EdgeS001G034082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G034082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G034082P02AtanP4 = N3.frac (63838656510566040434787826323108201166399460704546440503846261444295480821600481) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e1230053013fd040
  have hBridge2 : q11EdgeS001G034082P02AtanP3 = N3.frac (714188419730345564674488175909205619634289790731595234898761) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_744fb413e1983e0e
  have hBridge3 : q11EdgeS001G034082P02AtanDown = N3.frac (9454432539) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9454432539 : Int) * (9454432539 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (89386294634501986521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P02AtanDown ^ 2) = (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) := pow_two q11EdgeS001G034082P02AtanDown
  have hBridge10 : (q11EdgeS001G034082P02AtanDown ^ 2) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (714188419730345564674488175909205619634289790731595234898761 : Int) * (89386294634501986521 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (63838656510566040434787826323108201166399460704546440503846261444295480821600481 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P02AtanP3 * (q11EdgeS001G034082P02AtanDown ^ 2)) = N3.frac (63838656510566040434787826323108201166399460704546440503846261444295480821600481) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63838656510566040434787826323108201166399460704546440503846261444295480821600481 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (63838656510566040434787826323108201166399460704546440503846261444295480821600481 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P02AtanP3 * (q11EdgeS001G034082P02AtanDown ^ 2)) = q11EdgeS001G034082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P02AtanDown ^ 2) 3 q11EdgeS001G034082P02AtanP3 q11EdgeS001G034082P02AtanP4 q11EdgeS001G034082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b60d4d06d3d120b9 : q11EdgeS001G034082P02AtanP5 = N3.frac (5706300959924224569505755153372375020430613963285382361588104812250649499175555309815776401109116601) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G034082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P02AtanP5_exact : (q11EdgeS001G034082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G034082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G034082P02AtanP5 = N3.frac (5706300959924224569505755153372375020430613963285382361588104812250649499175555309815776401109116601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b60d4d06d3d120b9
  have hBridge2 : q11EdgeS001G034082P02AtanP4 = N3.frac (63838656510566040434787826323108201166399460704546440503846261444295480821600481) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e1230053013fd040
  have hBridge3 : q11EdgeS001G034082P02AtanDown = N3.frac (9454432539) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9454432539 : Int) * (9454432539 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (89386294634501986521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P02AtanDown ^ 2) = (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) := pow_two q11EdgeS001G034082P02AtanDown
  have hBridge10 : (q11EdgeS001G034082P02AtanDown ^ 2) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63838656510566040434787826323108201166399460704546440503846261444295480821600481 : Int) * (89386294634501986521 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (5706300959924224569505755153372375020430613963285382361588104812250649499175555309815776401109116601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P02AtanP4 * (q11EdgeS001G034082P02AtanDown ^ 2)) = N3.frac (5706300959924224569505755153372375020430613963285382361588104812250649499175555309815776401109116601) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5706300959924224569505755153372375020430613963285382361588104812250649499175555309815776401109116601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (5706300959924224569505755153372375020430613963285382361588104812250649499175555309815776401109116601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P02AtanP4 * (q11EdgeS001G034082P02AtanDown ^ 2)) = q11EdgeS001G034082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P02AtanDown ^ 2) 4 q11EdgeS001G034082P02AtanP4 q11EdgeS001G034082P02AtanP5 q11EdgeS001G034082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_07362afe62cacbdf : q11EdgeS001G034082P02AtanP6 = N3.frac (510065098876928249850474563813275889011471849229754914223584711719358185560855788735837671029221159626953285017919335121) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G034082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P02AtanP6_exact : (q11EdgeS001G034082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G034082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G034082P02AtanP6 = N3.frac (510065098876928249850474563813275889011471849229754914223584711719358185560855788735837671029221159626953285017919335121) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_07362afe62cacbdf
  have hBridge2 : q11EdgeS001G034082P02AtanP5 = N3.frac (5706300959924224569505755153372375020430613963285382361588104812250649499175555309815776401109116601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b60d4d06d3d120b9
  have hBridge3 : q11EdgeS001G034082P02AtanDown = N3.frac (9454432539) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9454432539 : Int) * (9454432539 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (89386294634501986521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P02AtanDown ^ 2) = (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanDown) := pow_two q11EdgeS001G034082P02AtanDown
  have hBridge10 : (q11EdgeS001G034082P02AtanDown ^ 2) = N3.frac (89386294634501986521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5706300959924224569505755153372375020430613963285382361588104812250649499175555309815776401109116601 : Int) * (89386294634501986521 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (510065098876928249850474563813275889011471849229754914223584711719358185560855788735837671029221159626953285017919335121 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P02AtanP5 * (q11EdgeS001G034082P02AtanDown ^ 2)) = N3.frac (510065098876928249850474563813275889011471849229754914223584711719358185560855788735837671029221159626953285017919335121) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (510065098876928249850474563813275889011471849229754914223584711719358185560855788735837671029221159626953285017919335121 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (510065098876928249850474563813275889011471849229754914223584711719358185560855788735837671029221159626953285017919335121 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P02AtanP5 * (q11EdgeS001G034082P02AtanDown ^ 2)) = q11EdgeS001G034082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P02AtanDown ^ 2) 5 q11EdgeS001G034082P02AtanP5 q11EdgeS001G034082P02AtanP6 q11EdgeS001G034082P02AtanP5_exact hBridge19
def q11EdgeS001G034082P02AtanSeries : QI := ⟨((2146218762304733974807986849096441931742398935895761107794904419986859854841822706595095539275148842781364705551707391513849962197422854645585111669 : Rat) / (5005 * 2 ^ 481)), ((2146218762333158217843024019720444327028692283408037058305641273106985295030401093383909712428757067210070949718240976172879245441002313542563698059 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS001G034082P02AtanShifted : QI := ⟨((2146218762304733974807986849096441931742398935895761107794904419986859854841822706595095539275148842781364705551707391513849962197422854645585111669 : Rat) / (5005 * 2 ^ 481)), ((2146218762333158217843024019720444327028692283408037058305641273106985295030401093383909712428757067210070949718240976172879245441002313542563698059 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS001G034082P02AtanPositive : QI := ⟨((895292837321539294653247698618414602126525832057039503948558036227339210844846603100262009034285114255042835418481088789367291328111487889479697796093049827140321 : Rat) / (95462799072265625 * 2 ^ 481)), ((895292837322081444067143890893792215317499920513449414610512042234734139706256347222158066710248277511034343227640584292136353773679684384018877742472680462966047 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS001G034082P02AtanValue : QI := ⟨((412898083099 : Rat) / 274877906944), ((825796166199 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_be7015d77a99cad0 : q11EdgeS001G034082P02AtanSeries.lo = N3.frac (2146218762304733974807986849096441931742398935895761107794904419986859854841822706595095539275148842781364705551707391513849962197422854645585111669) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G034082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_25502cf93b84356c : q11EdgeS001G034082P02AtanSeries.hi = N3.frac (2146218762333158217843024019720444327028692283408037058305641273106985295030401093383909712428757067210070949718240976172879245441002313542563698059) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G034082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P02AtanSeries_exact : atser q11EdgeS001G034082P02AtanRatio = q11EdgeS001G034082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G034082P02AtanRatio q11EdgeS001G034082P02AtanDown q11EdgeS001G034082P02AtanUp q11EdgeS001G034082P02AtanH0 q11EdgeS001G034082P02AtanP6 q11EdgeS001G034082P02AtanSeries
    q11EdgeS001G034082P02AtanDown_exact q11EdgeS001G034082P02AtanUp_exact q11EdgeS001G034082P02AtanH0_exact q11EdgeS001G034082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P02AtanDown = N3.frac (9454432539) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G034082P02AtanUp = N3.frac (75635460313) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G034082P02AtanH0 = N3.frac (924433102281988112964641793328818374793188622782310854367310989266963070266474268239974926822870587439842854106293) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_2e73e3c26a13932e
  have hBridge7 : q11EdgeS001G034082P02AtanP6 = N3.frac (510065098876928249850474563813275889011471849229754914223584711719358185560855788735837671029221159626953285017919335121) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_07362afe62cacbdf
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (9454432539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9454432539 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G034082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (9454432539 : Int) * (924433102281988112964641793328818374793188622782310854367310989266963070266474268239974926822870587439842854106293 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (8739990402343543568824117127327293569065819910797676455143195274857855409238697722454233208698291571277294984909166303867927 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanH0) = N3.frac (8739990402343543568824117127327293569065819910797676455143195274857855409238697722454233208698291571277294984909166303867927) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9454432539 : Int) * (510065098876928249850474563813275889011471849229754914223584711719358185560855788735837671029221159626953285017919335121 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (4822376067830282801754648600708067485254211995640296948030613219702434665762554933710613352400646151404380239306357760045227902219 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanP6) = N3.frac (4822376067830282801754648600708067485254211995640296948030613219702434665762554933710613352400646151404380239306357760045227902219) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4822376067830282801754648600708067485254211995640296948030613219702434665762554933710613352400646151404380239306357760045227902219 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (4822376067830282801754648600708067485254211995640296948030613219702434665762554933710613352400646151404380239306357760045227902219 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanP6) / (13 : Rat)) = N3.frac (4822376067830282801754648600708067485254211995640296948030613219702434665762554933710613352400646151404380239306357760045227902219) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((8739990402343543568824117127327293569065819910797676455143195274857855409238697722454233208698291571277294984909166303867927 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (4822376067830282801754648600708067485254211995640296948030613219702434665762554933710613352400646151404380239306357760045227902219 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2146218762304733974807986849096441931742398935895761107794904419986859854841822706595095539275148842781364705551707391513849962197422854645585111669 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanH0) - ((q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanP6) / (13 : Rat))) = N3.frac (2146218762304733974807986849096441931742398935895761107794904419986859854841822706595095539275148842781364705551707391513849962197422854645585111669) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((8739990402343543568824117127327293569065819910797676455143195274857855409238697722454233208698291571277294984909166303867927 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (4822376067830282801754648600708067485254211995640296948030613219702434665762554933710613352400646151404380239306357760045227902219 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2146218762304737688037559078414199282821821481107724753538141063015509838414001877469788176442447799953646054049243972886634228092898089471069820299 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanH0) + ((q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanP6) / (13 : Rat))) = N3.frac (2146218762304737688037559078414199282821821481107724753538141063015509838414001877469788176442447799953646054049243972886634228092898089471069820299) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((75635460313 : Int) * 137438953472 - (9454432539 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G034082P02AtanUp - q11EdgeS001G034082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((2146218762304737688037559078414199282821821481107724753538141063015509838414001877469788176442447799953646054049243972886634228092898089471069820299 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2146218762333158217843024019720444327028692283408037058305641273106985295030401093383909712428757067210070949718240976172879245441002313542563698059 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanH0) + ((q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G034082P02AtanUp - q11EdgeS001G034082P02AtanDown)) = N3.frac (2146218762333158217843024019720444327028692283408037058305641273106985295030401093383909712428757067210070949718240976172879245441002313542563698059) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G034082P02AtanSeries.lo = N3.frac (2146218762304733974807986849096441931742398935895761107794904419986859854841822706595095539275148842781364705551707391513849962197422854645585111669) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_be7015d77a99cad0
  have hBridge52 : q11EdgeS001G034082P02AtanSeries.hi = N3.frac (2146218762333158217843024019720444327028692283408037058305641273106985295030401093383909712428757067210070949718240976172879245441002313542563698059) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_25502cf93b84356c
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (2146218762304733974807986849096441931742398935895761107794904419986859854841822706595095539275148842781364705551707391513849962197422854645585111669 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2146218762304733974807986849096441931742398935895761107794904419986859854841822706595095539275148842781364705551707391513849962197422854645585111669 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanH0) - ((q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanP6) / (13 : Rat))) = q11EdgeS001G034082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (2146218762333158217843024019720444327028692283408037058305641273106985295030401093383909712428757067210070949718240976172879245441002313542563698059 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2146218762333158217843024019720444327028692283408037058305641273106985295030401093383909712428757067210070949718240976172879245441002313542563698059 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanH0) + ((q11EdgeS001G034082P02AtanDown * q11EdgeS001G034082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G034082P02AtanUp - q11EdgeS001G034082P02AtanDown)) = q11EdgeS001G034082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_95bc0a6a6fbdd953 : q11EdgeS001G034082P02AtanShifted.lo = N3.frac (2146218762304733974807986849096441931742398935895761107794904419986859854841822706595095539275148842781364705551707391513849962197422854645585111669) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G034082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f20c3748c595ecf4 : q11EdgeS001G034082P02AtanShifted.hi = N3.frac (2146218762333158217843024019720444327028692283408037058305641273106985295030401093383909712428757067210070949718240976172879245441002313542563698059) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G034082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P02AtanShifted_exact : atanS q11EdgeS001G034082P02AtanReduced = q11EdgeS001G034082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G034082P02AtanReduced q11EdgeS001G034082P02AtanRatio q11EdgeS001G034082P02AtanIndex q11EdgeS001G034082P02AtanSeries q11EdgeS001G034082P02AtanShifted
    q11EdgeS001G034082P02AtanIndex_exact q11EdgeS001G034082P02AtanRatio_exact q11EdgeS001G034082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P02AtanSeries.lo = N3.frac (2146218762304733974807986849096441931742398935895761107794904419986859854841822706595095539275148842781364705551707391513849962197422854645585111669) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_be7015d77a99cad0
  have hBridge5 : q11EdgeS001G034082P02AtanSeries.hi = N3.frac (2146218762333158217843024019720444327028692283408037058305641273106985295030401093383909712428757067210070949718240976172879245441002313542563698059) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_25502cf93b84356c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (2146218762304733974807986849096441931742398935895761107794904419986859854841822706595095539275148842781364705551707391513849962197422854645585111669 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2146218762304733974807986849096441931742398935895761107794904419986859854841822706595095539275148842781364705551707391513849962197422854645585111669 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G034082P02AtanSeries.lo) = N3.frac (2146218762304733974807986849096441931742398935895761107794904419986859854841822706595095539275148842781364705551707391513849962197422854645585111669) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (2146218762333158217843024019720444327028692283408037058305641273106985295030401093383909712428757067210070949718240976172879245441002313542563698059 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2146218762333158217843024019720444327028692283408037058305641273106985295030401093383909712428757067210070949718240976172879245441002313542563698059 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G034082P02AtanSeries.hi) = N3.frac (2146218762333158217843024019720444327028692283408037058305641273106985295030401093383909712428757067210070949718240976172879245441002313542563698059) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G034082P02AtanShifted.lo = N3.frac (2146218762304733974807986849096441931742398935895761107794904419986859854841822706595095539275148842781364705551707391513849962197422854645585111669) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_95bc0a6a6fbdd953
  have hBridge17 : q11EdgeS001G034082P02AtanShifted.hi = N3.frac (2146218762333158217843024019720444327028692283408037058305641273106985295030401093383909712428757067210070949718240976172879245441002313542563698059) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f20c3748c595ecf4
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (2146218762304733974807986849096441931742398935895761107794904419986859854841822706595095539275148842781364705551707391513849962197422854645585111669 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2146218762304733974807986849096441931742398935895761107794904419986859854841822706595095539275148842781364705551707391513849962197422854645585111669 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G034082P02AtanSeries.lo) = q11EdgeS001G034082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (2146218762333158217843024019720444327028692283408037058305641273106985295030401093383909712428757067210070949718240976172879245441002313542563698059 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2146218762333158217843024019720444327028692283408037058305641273106985295030401093383909712428757067210070949718240976172879245441002313542563698059 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G034082P02AtanSeries.hi) = q11EdgeS001G034082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G034082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_966ec3ad54acc7e1 : q11EdgeS001G034082P02AtanPositive.lo = N3.frac (895292837321539294653247698618414602126525832057039503948558036227339210844846603100262009034285114255042835418481088789367291328111487889479697796093049827140321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G034082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d58a487f48f3be70 : q11EdgeS001G034082P02AtanPositive.hi = N3.frac (895292837322081444067143890893792215317499920513449414610512042234734139706256347222158066710248277511034343227640584292136353773679684384018877742472680462966047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G034082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P02AtanPositive_exact : atanP q11EdgeS001G034082P02AtanMagnitude = q11EdgeS001G034082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G034082P02AtanMagnitude q11EdgeS001G034082P02AtanReduced q11EdgeS001G034082P02AtanShifted q11EdgeS001G034082P02AtanPositive
    q11EdgeS001G034082P02AtanReduced_exact q11EdgeS001G034082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P02AtanMagnitude = N3.frac (380854484477246653429) (26198999190000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt7 : (1 : Int) * 26198999190000000000 < (380854484477246653429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354655485287246653428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G034082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G034082P02AtanShifted.lo = N3.frac (2146218762304733974807986849096441931742398935895761107794904419986859854841822706595095539275148842781364705551707391513849962197422854645585111669) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_95bc0a6a6fbdd953
  have hBridge24 : q11EdgeS001G034082P02AtanShifted.hi = N3.frac (2146218762333158217843024019720444327028692283408037058305641273106985295030401093383909712428757067210070949718240976172879245441002313542563698059) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f20c3748c595ecf4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (2146218762333158217843024019720444327028692283408037058305641273106985295030401093383909712428757067210070949718240976172879245441002313542563698059 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (895292837321539294653247698618414602126525832057039503948558036227339210844846603100262009034285114255042835418481088789367291328111487889479697796093049827140321 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082P02AtanShifted.hi) = N3.frac (895292837321539294653247698618414602126525832057039503948558036227339210844846603100262009034285114255042835418481088789367291328111487889479697796093049827140321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (2146218762304733974807986849096441931742398935895761107794904419986859854841822706595095539275148842781364705551707391513849962197422854645585111669 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (895292837322081444067143890893792215317499920513449414610512042234734139706256347222158066710248277511034343227640584292136353773679684384018877742472680462966047 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082P02AtanShifted.lo) = N3.frac (895292837322081444067143890893792215317499920513449414610512042234734139706256347222158066710248277511034343227640584292136353773679684384018877742472680462966047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G034082P02AtanPositive.lo = N3.frac (895292837321539294653247698618414602126525832057039503948558036227339210844846603100262009034285114255042835418481088789367291328111487889479697796093049827140321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_966ec3ad54acc7e1
  have hBridge46 : q11EdgeS001G034082P02AtanPositive.hi = N3.frac (895292837322081444067143890893792215317499920513449414610512042234734139706256347222158066710248277511034343227640584292136353773679684384018877742472680462966047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d58a487f48f3be70
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (895292837321539294653247698618414602126525832057039503948558036227339210844846603100262009034285114255042835418481088789367291328111487889479697796093049827140321 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (895292837321539294653247698618414602126525832057039503948558036227339210844846603100262009034285114255042835418481088789367291328111487889479697796093049827140321 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082P02AtanShifted.hi) = q11EdgeS001G034082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (895292837322081444067143890893792215317499920513449414610512042234734139706256347222158066710248277511034343227640584292136353773679684384018877742472680462966047 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (895292837322081444067143890893792215317499920513449414610512042234734139706256347222158066710248277511034343227640584292136353773679684384018877742472680462966047 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082P02AtanShifted.lo) = q11EdgeS001G034082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G034082P02AtanValue_exact : atanI q11EdgeS001G034082P02AtanArgument = q11EdgeS001G034082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G034082P02AtanArgument q11EdgeS001G034082P02AtanMagnitude q11EdgeS001G034082P02AtanPositive q11EdgeS001G034082P02AtanValue
    q11EdgeS001G034082P02AtanMagnitude_exact q11EdgeS001G034082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P02AtanArgument = N3.frac (380854484477246653429) (26198999190000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26198999190000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26198999189999999999 rfl
  have hInt7 : (0 : Int) * 26198999190000000000 ≤ (380854484477246653429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380854484477246653429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G034082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082P02AtanPositive.lo = N3.frac (895292837321539294653247698618414602126525832057039503948558036227339210844846603100262009034285114255042835418481088789367291328111487889479697796093049827140321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_966ec3ad54acc7e1
  have hBridge10 : q11EdgeS001G034082P02AtanPositive.hi = N3.frac (895292837322081444067143890893792215317499920513449414610512042234734139706256347222158066710248277511034343227640584292136353773679684384018877742472680462966047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d58a487f48f3be70
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1651592332396 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (895292837321539294653247698618414602126525832057039503948558036227339210844846603100262009034285114255042835418481088789367291328111487889479697796093049827140321 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 537726808546553815016599813705612888963552614142572698020730484769784732433950439966709255138346084588873973362416900005650509847147668607929748599329765873156096 rfl
  have hInt13 : (895292837321539294653247698618414602126525832057039503948558036227339210844846603100262009034285114255042835418481088789367291328111487889479697796093049827140321 : Int) * 1099511627776 < ((1651592332396 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 58294900679350310886144255779662278893492891535153307916848883170163752093367634400895269315113743431410060995136206210464187352667618713465451400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS001G034082P02AtanPositive.lo) = N3.frac (1651592332396) 1099511627776 := root129_rdn_cert (1651592332396 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1651592332398 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (895292837322081444067143890893792215317499920513449414610512042234734139706256347222158066710248277511034343227640584292136353773679684384018877742472680462966047 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 537804683891456412102572468897947270851579201488633510118032042526186317480214504374541910894141192650162401661427158729614937574723219138578627045711621990121471 rfl
  have hInt17 : (895292837322081444067143890893792215317499920513449414610512042234734139706256347222158066710248277511034343227640584292136353773679684384018877742472680462966047 : Int) * 1099511627776 ≤ (1651592332398 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 58217025334447713800171600587327897005466304189092495819547325413762167047103569993062613559318635370121632696125947486499759625092068182816572954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS001G034082P02AtanPositive.hi) = N3.frac (1651592332398) 1099511627776 := root129_rup_cert (1651592332398 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G034082P02AtanValue.lo = N3.frac (412898083099) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G034082P02AtanValue.hi = N3.frac (825796166199) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1651592332396 : Int) * 274877906944 = (412898083099 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G034082P02AtanPositive.lo) = q11EdgeS001G034082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1651592332398 : Int) * 549755813888 = (825796166199 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G034082P02AtanPositive.hi) = q11EdgeS001G034082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G034082P02 : EV := ⟨⟨((-132247277217 : Rat) / 274877906944), ((-528989108865 : Rat) / 1099511627776)⟩, ⟨((1414397711867 : Rat) / 2199023255552), ((1414397711869 : Rat) / 2199023255552)⟩, ⟨((412898083099 : Rat) / 274877906944), ((825796166199 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G034082P02AtU_exact : edge q11EdgeS001G034082P02U q11EdgeS001G034082Y = q11EdgeS001G034082P02 := by
  refine q11Edge082_exact q11EdgeS001G034082P02U q11EdgeS001G034082Y q11EdgeS001G034082P02LogArgument q11EdgeS001G034082P02AtanArgument q11EdgeS001G034082P02LogValue q11EdgeS001G034082P02AtanValue q11EdgeS001G034082P02
    q11EdgeS001G034082P02LogArgument_exact q11EdgeS001G034082P02AtanArgument_exact q11EdgeS001G034082P02LogValue_exact q11EdgeS001G034082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P02U = N3.frac (380854484477246653429) (200654437900266605000) := rfl
  have hBridge5 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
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
  have hInt17 : 0 < (200654437900266605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200654437900266604999 rfl
  have hInt18 : (0 : Int) * 200654437900266605000 ≤ (380854484477246653429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380854484477246653429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G034082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40130887580053321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40130887580053320 rfl
  have hInt22 : (0 : Int) * 40130887580053321 ≤ (5239799838000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5239799838000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G034082P02LogValue.lo = N3.frac (1414397711867) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G034082P02LogValue.hi = N3.frac (1414397711869) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1414397711867 : Int) * (2199023255552 : Int) = (1414397711867 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P02LogValue.lo) = N3.frac (1414397711867) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1414397711869 : Int) * (2199023255552 : Int) = (1414397711869 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P02LogValue.hi) = N3.frac (1414397711869) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G034082P02AtanValue.lo = N3.frac (412898083099) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G034082P02AtanValue.hi = N3.frac (825796166199) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1414397711867 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-784625543685 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P02LogValue.lo) - (1 : Rat)) = N3.frac (-784625543685) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (88248755054480176963169288192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (380854484477246653429 : Int) * (-784625543685 : Int) * (88248755054480176963169288192000 : Int) = (-59765631389566009691715178909173 : Int) * 200654437900266605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P02LogValue.lo) - (1 : Rat))) = N3.frac (-59765631389566009691715178909173) (88248755054480176963169288192000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86180424857890797815595008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5239799838000000 : Int) * (412898083099 : Int) * (86180424857890797815595008 : Int) = (16902369601036333890328125 : Int) * 40130887580053321 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G034082Y * q11EdgeS001G034082P02AtanValue.lo) = N3.frac (16902369601036333890328125) (86180424857890797815595008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (88248755054480176963169288192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86180424857890797815595008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (88248755054480176963169288192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-59765631389566009691715178909173 : Int) * 86180424857890797815595008 + (16902369601036333890328125 : Int) * 88248755054480176963169288192000) * (88248755054480176963169288192000 : Int) = (-42457604918104803788019178909173 : Int) * 88248755054480176963169288192000 * 86180424857890797815595008 := rfl
  have hBridge57 : ((q11EdgeS001G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P02AtanValue.lo)) = N3.frac (-42457604918104803788019178909173) (88248755054480176963169288192000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1414397711869 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-784625543683 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P02LogValue.hi) - (1 : Rat)) = N3.frac (-784625543683) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441243775272400884815846440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (380854484477246653429 : Int) * (-784625543683 : Int) * (441243775272400884815846440960000 : Int) = (-298828156947068339489621401239007 : Int) * 200654437900266605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P02LogValue.hi) - (1 : Rat))) = N3.frac (-298828156947068339489621401239007) (441243775272400884815846440960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172360849715781595631190016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5239799838000000 : Int) * (825796166199 : Int) * (172360849715781595631190016 : Int) = (33804739202113603716890625 : Int) * 40130887580053321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G034082Y * q11EdgeS001G034082P02AtanValue.hi) = N3.frac (33804739202113603716890625) (172360849715781595631190016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441243775272400884815846440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172360849715781595631190016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441243775272400884815846440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-298828156947068339489621401239007 : Int) * 172360849715781595631190016 + (33804739202113603716890625 : Int) * 441243775272400884815846440960000) * (441243775272400884815846440960000 : Int) = (-212288024589657513974381401239007 : Int) * 441243775272400884815846440960000 * 172360849715781595631190016 := rfl
  have hBridge77 : ((q11EdgeS001G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P02AtanValue.hi)) = N3.frac (-212288024589657513974381401239007) (441243775272400884815846440960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (88248755054480176963169288192000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-528989108868 : Int) * 88248755054480176963169288192000 ≤ (-42457604918104803788019178909173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4163616787805968580181598666752 rfl
  have hInt80 : (-42457604918104803788019178909173 : Int) * 1099511627776 < ((-528989108868 : Int)+1) * 88248755054480176963169288192000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84085138266674208382987689525247 rfl
  have hBridge81 : (rdn ((q11EdgeS001G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P02AtanValue.lo))) = N3.frac (-528989108868) 1099511627776 := root129_rdn_cert (-528989108868 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441243775272400884815846440960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-528989108865 : Int)-1) * 441243775272400884815846440960000 < (-212288024589657513974381401239007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91062818722957679967711755501567 rfl
  have hInt84 : (-212288024589657513974381401239007 : Int) * 1099511627776 ≤ (-528989108865 : Int) * 441243775272400884815846440960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 350180956549443204848134685458432 rfl
  have hBridge85 : (rup ((q11EdgeS001G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P02AtanValue.hi))) = N3.frac (-528989108865) 1099511627776 := root129_rup_cert (-528989108865 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G034082P02.g.lo = N3.frac (-132247277217) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-528989108868 : Int) * 274877906944 = (-132247277217 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P02AtanValue.lo))) = q11EdgeS001G034082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G034082P02.g.hi = N3.frac (-528989108865) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-528989108865 : Int) * 1099511627776 = (-528989108865 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G034082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P02AtanValue.hi))) = q11EdgeS001G034082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G034082P02.l.lo = N3.frac (1414397711867) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1414397711867 : Int) * 2199023255552 = (1414397711867 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P02LogValue.lo) = q11EdgeS001G034082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G034082P02.l.hi = N3.frac (1414397711869) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1414397711869 : Int) * 2199023255552 = (1414397711869 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P02LogValue.hi) = q11EdgeS001G034082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G034082P02.a.lo = N3.frac (412898083099) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (412898083099 : Int) * 274877906944 = (412898083099 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G034082P02AtanValue.lo = q11EdgeS001G034082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G034082P02.a.hi = N3.frac (825796166199) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (825796166199 : Int) * 549755813888 = (825796166199 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G034082P02AtanValue.hi = q11EdgeS001G034082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G034082P02_exact : edge (q11EdgeS001G034082X - pinnedEdge 2) q11EdgeS001G034082Y = q11EdgeS001G034082P02 := by
  rw [q11EdgeS001G034082P02U_exact]
  exact q11EdgeS001G034082P02AtU_exact

end Li2Lean.P0.Q11Data
end
