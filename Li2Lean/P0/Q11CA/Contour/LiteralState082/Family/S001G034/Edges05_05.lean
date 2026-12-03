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
def q11EdgeS001G034082P05U : Rat := ((152804535132323338277 : Rat) / 100327218950133302500)
def q11EdgeS001G034082P05LogArgument : Rat := ((23520822846644842531663838242769373328729 : Rat) / 10065550862267986840708182519556506250000)
def q11EdgeS001G034082P05AtanArgument : Rat := ((11754195010178718329 : Rat) / 1007653815000000000)
theorem q11EdgeS001G034082P05U_exact : q11EdgeS001G034082X - pinnedEdge 5 = q11EdgeS001G034082P05U := by
  have hBridge1 : q11EdgeS001G034082X = N3.frac (481181703427379955929) (200654437900266605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100327218950133302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481181703427379955929 : Int) * 32 - (28 : Int) * 200654437900266605000) * (100327218950133302500 : Int) = (152804535132323338277 : Int) * 200654437900266605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G034082X - pinnedEdge 5) = N3.frac (152804535132323338277) (100327218950133302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G034082P05U = N3.frac (152804535132323338277) (100327218950133302500) := rfl
  have hInt9 : (100327218950133302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (100327218950133302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (152804535132323338277 : Int) * 100327218950133302500 = (152804535132323338277 : Int) * 100327218950133302500 := rfl
  have hBridge12 : (q11EdgeS001G034082X - pinnedEdge 5) = q11EdgeS001G034082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G034082P05LogArgument_exact : q11EdgeS001G034082P05U ^ 2 + q11EdgeS001G034082Y ^ 2 = q11EdgeS001G034082P05LogArgument := by
  have hBridge1 : q11EdgeS001G034082P05U = N3.frac (152804535132323338277) (100327218950133302500) := rfl
  have hInt2 : (100327218950133302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (100327218950133302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10065550862267986840708182519556506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (152804535132323338277 : Int) * (152804535132323338277 : Int) * (10065550862267986840708182519556506250000 : Int) = (23349225957005437367638838242769373328729 : Int) * 100327218950133302500 * 100327218950133302500 := rfl
  have hBridge6 : (q11EdgeS001G034082P05U * q11EdgeS001G034082P05U) = N3.frac (23349225957005437367638838242769373328729) (10065550862267986840708182519556506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P05U ^ 2) = (q11EdgeS001G034082P05U * q11EdgeS001G034082P05U) := pow_two q11EdgeS001G034082P05U
  have hBridge8 : (q11EdgeS001G034082P05U ^ 2) = N3.frac (23349225957005437367638838242769373328729) (10065550862267986840708182519556506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
  have hInt10 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1610488137962877894513309203129041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5239799838000000 : Int) * (5239799838000000 : Int) * (1610488137962877894513309203129041 : Int) = (27455502342304826244000000000000 : Int) * 40130887580053321 * 40130887580053321 := rfl
  have hBridge14 : (q11EdgeS001G034082Y * q11EdgeS001G034082Y) = N3.frac (27455502342304826244000000000000) (1610488137962877894513309203129041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G034082Y ^ 2) = (q11EdgeS001G034082Y * q11EdgeS001G034082Y) := pow_two q11EdgeS001G034082Y
  have hBridge16 : (q11EdgeS001G034082Y ^ 2) = N3.frac (27455502342304826244000000000000) (1610488137962877894513309203129041) := hBridge15.trans hBridge14
  have hInt17 : (10065550862267986840708182519556506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1610488137962877894513309203129041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10065550862267986840708182519556506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23349225957005437367638838242769373328729 : Int) * 1610488137962877894513309203129041 + (27455502342304826244000000000000 : Int) * 10065550862267986840708182519556506250000) * (10065550862267986840708182519556506250000 : Int) = (23520822846644842531663838242769373328729 : Int) * 10065550862267986840708182519556506250000 * 1610488137962877894513309203129041 := rfl
  have hBridge21 : ((q11EdgeS001G034082P05U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = N3.frac (23520822846644842531663838242769373328729) (10065550862267986840708182519556506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G034082P05LogArgument = N3.frac (23520822846644842531663838242769373328729) (10065550862267986840708182519556506250000) := rfl
  have hInt23 : (10065550862267986840708182519556506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10065550862267986840708182519556506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23520822846644842531663838242769373328729 : Int) * 10065550862267986840708182519556506250000 = (23520822846644842531663838242769373328729 : Int) * 10065550862267986840708182519556506250000 := rfl
  have hBridge26 : ((q11EdgeS001G034082P05U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = q11EdgeS001G034082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G034082P05AtanArgument_exact : q11EdgeS001G034082P05U / q11EdgeS001G034082Y = q11EdgeS001G034082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G034082P05U = N3.frac (152804535132323338277) (100327218950133302500) := rfl
  have hBridge2 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
  have hInt3 : (100327218950133302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1007653815000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5239799838000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (152804535132323338277 : Int) * 40130887580053321 * (1007653815000000000 : Int) = (11754195010178718329 : Int) * 100327218950133302500 * (5239799838000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G034082P05U / q11EdgeS001G034082Y) = N3.frac (11754195010178718329) (1007653815000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G034082P05AtanArgument = N3.frac (11754195010178718329) (1007653815000000000) := rfl
  have hInt10 : (1007653815000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1007653815000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11754195010178718329 : Int) * 1007653815000000000 = (11754195010178718329 : Int) * 1007653815000000000 := rfl
  have hBridge13 : (q11EdgeS001G034082P05U / q11EdgeS001G034082Y) = q11EdgeS001G034082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G034082P05LogK : Int := 1
def q11EdgeS001G034082P05LogDown : Rat := ((642324959871 : Rat) / 549755813888)
def q11EdgeS001G034082P05LogUp : Rat := ((1284649919743 : Rat) / 1099511627776)
def q11EdgeS001G034082P05LogY : Rat := ((92569145983 : Rat) / 1192080773759)
theorem q11EdgeS001G034082P05LogK_exact : logRed q11EdgeS001G034082P05LogArgument = q11EdgeS001G034082P05LogK := by
  have hBridge1 : q11EdgeS001G034082P05LogArgument = N3.frac (23520822846644842531663838242769373328729) (10065550862267986840708182519556506250000) := rfl
  have hInt2 : (10065550862267986840708182519556506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4057291911118276732714812580998693431369 : Int) * 23520822846644842531663838242769373328729 + (-9480936074375510225813351053077699576262 : Int) * 10065550862267986840708182519556506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G034082P05LogArgument.num = (23520822846644842531663838242769373328729 : Int) ∧ q11EdgeS001G034082P05LogArgument.den = (10065550862267986840708182519556506250000 : Nat) := N3.canonical hInt2 (4057291911118276732714812580998693431369) (-9480936074375510225813351053077699576262) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 23520822846644842531663838242769373328729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23520822846644842531663838242769373328729 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23520822846644842531663838242769373328729 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 10065550862267986840708182519556506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10065550862267986840708182519556506250000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10065550862267986840708182519556506250000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (10065550862267986840708182519556506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23520822846644842531663838242769373328729 : Int) * 1 * (40262203449071947362832730078226025000000 : Int) = (23520822846644842531663838242769373328729 : Int) * 10065550862267986840708182519556506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G034082P05LogArgument / pow2z (2 : Int)) = N3.frac (23520822846644842531663838242769373328729) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (40262203449071947362832730078226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40262203449071947362832730078226024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23520822846644842531663838242769373328729 : Int) * 3 ≤ (4 : Int) * 40262203449071947362832730078226025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90486345256353261856339405584595980013813 rfl
  have hBridge42 : (q11EdgeS001G034082P05LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (40262203449071947362832730078226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40262203449071947362832730078226024999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (23520822846644842531663838242769373328729 : Int) * 3 < (2 : Int) * 40262203449071947362832730078226025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9961938358209367130673945428143930013812 rfl
  have hBridge46 : (q11EdgeS001G034082P05LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G034082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G034082P05LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23520822846644842531663838242769373328729 : Int) - (Nat.log2 10065550862267986840708182519556506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS001G034082P05LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS001G034082P05LogDown_exact : rdn (q11EdgeS001G034082P05LogArgument / pow2z q11EdgeS001G034082P05LogK) = q11EdgeS001G034082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G034082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G034082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P05LogArgument = N3.frac (23520822846644842531663838242769373328729) (10065550862267986840708182519556506250000) := rfl
  have hInt10 : (10065550862267986840708182519556506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20131101724535973681416365039113012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23520822846644842531663838242769373328729 : Int) * 1 * (20131101724535973681416365039113012500000 : Int) = (23520822846644842531663838242769373328729 : Int) * 10065550862267986840708182519556506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P05LogArgument / pow2z q11EdgeS001G034082P05LogK) = N3.frac (23520822846644842531663838242769373328729) (20131101724535973681416365039113012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20131101724535973681416365039113012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1284649919742 : Int) * 20131101724535973681416365039113012500000 ≤ (23520822846644842531663838242769373328729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2224450121545983561406931837419560176704 rfl
  have hInt18 : (23520822846644842531663838242769373328729 : Int) * 1099511627776 < ((1284649919742 : Int)+1) * 20131101724535973681416365039113012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17906651602989990120009433201693452323295 rfl
  have hBridge19 : (rdn (q11EdgeS001G034082P05LogArgument / pow2z q11EdgeS001G034082P05LogK)) = N3.frac (1284649919742) 1099511627776 := root129_rdn_cert (1284649919742 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082P05LogDown = N3.frac (642324959871) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1284649919742 : Int) * 549755813888 = (642324959871 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G034082P05LogArgument / pow2z q11EdgeS001G034082P05LogK)) = q11EdgeS001G034082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082P05LogUp_exact : rup (q11EdgeS001G034082P05LogArgument / pow2z q11EdgeS001G034082P05LogK) = q11EdgeS001G034082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G034082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G034082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P05LogArgument = N3.frac (23520822846644842531663838242769373328729) (10065550862267986840708182519556506250000) := rfl
  have hInt10 : (10065550862267986840708182519556506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20131101724535973681416365039113012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23520822846644842531663838242769373328729 : Int) * 1 * (20131101724535973681416365039113012500000 : Int) = (23520822846644842531663838242769373328729 : Int) * 10065550862267986840708182519556506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P05LogArgument / pow2z q11EdgeS001G034082P05LogK) = N3.frac (23520822846644842531663838242769373328729) (20131101724535973681416365039113012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20131101724535973681416365039113012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1284649919743 : Int)-1) * 20131101724535973681416365039113012500000 < (23520822846644842531663838242769373328729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2224450121545983561406931837419560176703 rfl
  have hInt18 : (23520822846644842531663838242769373328729 : Int) * 1099511627776 ≤ (1284649919743 : Int) * 20131101724535973681416365039113012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17906651602989990120009433201693452323296 rfl
  have hBridge19 : (rup (q11EdgeS001G034082P05LogArgument / pow2z q11EdgeS001G034082P05LogK)) = N3.frac (1284649919743) 1099511627776 := root129_rup_cert (1284649919743 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082P05LogUp = N3.frac (1284649919743) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1284649919743 : Int) * 1099511627776 = (1284649919743 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G034082P05LogArgument / pow2z q11EdgeS001G034082P05LogK)) = q11EdgeS001G034082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082P05LogY_exact : logCoordinate q11EdgeS001G034082P05LogDown = q11EdgeS001G034082P05LogY := by
  have hBridge1 : q11EdgeS001G034082P05LogDown = N3.frac (642324959871) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((642324959871 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (92569145983 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G034082P05LogDown - (1 : Rat)) = N3.frac (92569145983) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((642324959871 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1192080773759 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G034082P05LogDown + (1 : Rat)) = N3.frac (1192080773759) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92569145983 : Int) * 549755813888 * (1192080773759 : Int) = (92569145983 : Int) * 549755813888 * (1192080773759 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G034082P05LogDown - (1 : Rat)) / (q11EdgeS001G034082P05LogDown + (1 : Rat))) = N3.frac (92569145983) (1192080773759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G034082P05LogDown = ((q11EdgeS001G034082P05LogDown - (1 : Rat)) / (q11EdgeS001G034082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G034082P05LogDown = N3.frac (92569145983) (1192080773759) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G034082P05LogY = N3.frac (92569145983) (1192080773759) := rfl
  have hInt23 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92569145983 : Int) * 1192080773759 = (92569145983 : Int) * 1192080773759 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G034082P05LogDown = q11EdgeS001G034082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G034082P05LogH0 : Rat := ((20120339478708290955510269194358399603811945205870161284887686648146369015641520539776086608901693859917061853746379669638508 : Rat) / 20079832001343844521066596849415177212435060347684627562522068793051314140263742852408417915835528546109357615112611769699465)
def q11EdgeS001G034082P05LogH1 : Rat := ((4727185924701547053017611022607526290451291846903548286007291762808129676335359976655523550135177187 : Rat) / 14130212975877553503293396591732537092332352515992372646734042407838408752542326744638553403614288265)
def q11EdgeS001G034082P05LogH2 : Rat := ((1997297151683924405174516939475369101371362458923723228308194918766497589088 : Rat) / 9943455638986219010290316593607033944203802607537881692119506860967410493065)
def q11EdgeS001G034082P05LogH3 : Rat := ((200863038785371685072270216579367918748911816239855 : Rat) / 1399445432468386355537826711617049399020838219886773)
def q11EdgeS001G034082P05LogH4 : Rat := ((15708743703916615258217492 : Rat) / 140684600545419758156018019)
def q11EdgeS001G034082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082P05LogP1 : Rat := ((8569046788021965036289 : Rat) / 1421056571165856142990081)
def q11EdgeS001G034082P05LogP2 : Rat := ((73428562855309555791321600242283177086891521 : Rat) / 2019401778453659964701048645912048194835264386561)
def q11EdgeS001G034082P05LogP3 : Rat := ((629212790684359318847097148680441529463454286106412333564971405569 : Rat) / 2869684167095589901959687328602318598615816048351481007826697506772701441)
def q11EdgeS001G034082P05LogP4 : Rat := ((5391753842996146224785470598607287736983694640404193069232122747625236532034570421693441 : Rat) / 4077983542821804762855237111611121815968932905048303794151238790140954906938622437125123637406721)
def q11EdgeS001G034082P05LogP5 : Rat := ((46202190950131213172699028382378779468930268994731077181813155963353213598087185485970333972032530464398280449 : Rat) / 5795045310633144161923981774722994866503624919966703481247350301024910285790401977607047017557151095558256165977665734401)
def q11EdgeS001G034082P05LogP6 : Rat := ((395908735960799373216910837937393644990091258184454907355075915784009486513719589823321062676517849493537377476965654064611484213761 : Rat) / 8235087218879109545366731427677862479259970834581646821898634093853485414375326758296246713506264123118706901374195948890262918911679808923476481)
theorem q11EdgeS001G034082P05LogH6_exact : hsum (q11EdgeS001G034082P05LogY ^ 2) 6 0 = q11EdgeS001G034082P05LogH6 := by
  have hBridge1 : q11EdgeS001G034082P05LogY = N3.frac (92569145983) (1192080773759) := rfl
  have hInt2 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92569145983 : Int) * (92569145983 : Int) * (1421056571165856142990081 : Int) = (8569046788021965036289 : Int) * 1192080773759 * 1192080773759 := rfl
  have hBridge6 : (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) = N3.frac (8569046788021965036289) (1421056571165856142990081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P05LogY ^ 2) = (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) := pow_two q11EdgeS001G034082P05LogY
  have hBridge8 : (q11EdgeS001G034082P05LogY ^ 2) = N3.frac (8569046788021965036289) (1421056571165856142990081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G034082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G034082P05LogH5_exact : hsum (q11EdgeS001G034082P05LogY ^ 2) 5 1 = q11EdgeS001G034082P05LogH5 := by
  have hBridge1 : q11EdgeS001G034082P05LogY = N3.frac (92569145983) (1192080773759) := rfl
  have hInt2 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92569145983 : Int) * (92569145983 : Int) * (1421056571165856142990081 : Int) = (8569046788021965036289 : Int) * 1192080773759 * 1192080773759 := rfl
  have hBridge6 : (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) = N3.frac (8569046788021965036289) (1421056571165856142990081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P05LogY ^ 2) = (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) := pow_two q11EdgeS001G034082P05LogY
  have hBridge8 : (q11EdgeS001G034082P05LogY ^ 2) = N3.frac (8569046788021965036289) (1421056571165856142990081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8569046788021965036289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1421056571165856142990081 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G034082P05LogY ^ 2) * q11EdgeS001G034082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082P05LogY ^ 2) * q11EdgeS001G034082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082P05LogY ^ 2) * q11EdgeS001G034082P05LogH6)) = q11EdgeS001G034082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P05LogY ^ 2) 5 0 q11EdgeS001G034082P05LogH6 q11EdgeS001G034082P05LogH5 q11EdgeS001G034082P05LogH6_exact hBridge32
theorem q11EdgeS001G034082P05LogH4_exact : hsum (q11EdgeS001G034082P05LogY ^ 2) 4 2 = q11EdgeS001G034082P05LogH4 := by
  have hBridge1 : q11EdgeS001G034082P05LogY = N3.frac (92569145983) (1192080773759) := rfl
  have hInt2 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92569145983 : Int) * (92569145983 : Int) * (1421056571165856142990081 : Int) = (8569046788021965036289 : Int) * 1192080773759 * 1192080773759 := rfl
  have hBridge6 : (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) = N3.frac (8569046788021965036289) (1421056571165856142990081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P05LogY ^ 2) = (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) := pow_two q11EdgeS001G034082P05LogY
  have hBridge8 : (q11EdgeS001G034082P05LogY ^ 2) = N3.frac (8569046788021965036289) (1421056571165856142990081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P05LogH4 = N3.frac (15708743703916615258217492) (140684600545419758156018019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15631622282824417572890891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8569046788021965036289 : Int) * (1 : Int) * (15631622282824417572890891 : Int) = (8569046788021965036289 : Int) * 1421056571165856142990081 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G034082P05LogY ^ 2) * q11EdgeS001G034082P05LogH5) = N3.frac (8569046788021965036289) (15631622282824417572890891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15631622282824417572890891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140684600545419758156018019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15631622282824417572890891 + (8569046788021965036289 : Int) * 9) * (140684600545419758156018019 : Int) = (15708743703916615258217492 : Int) * 9 * 15631622282824417572890891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082P05LogY ^ 2) * q11EdgeS001G034082P05LogH5)) = N3.frac (15708743703916615258217492) (140684600545419758156018019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140684600545419758156018019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140684600545419758156018019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15708743703916615258217492 : Int) * 140684600545419758156018019 = (15708743703916615258217492 : Int) * 140684600545419758156018019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082P05LogY ^ 2) * q11EdgeS001G034082P05LogH5)) = q11EdgeS001G034082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P05LogY ^ 2) 4 1 q11EdgeS001G034082P05LogH5 q11EdgeS001G034082P05LogH4 q11EdgeS001G034082P05LogH5_exact hBridge32
theorem q11EdgeS001G034082P05LogH3_exact : hsum (q11EdgeS001G034082P05LogY ^ 2) 3 3 = q11EdgeS001G034082P05LogH3 := by
  have hBridge1 : q11EdgeS001G034082P05LogY = N3.frac (92569145983) (1192080773759) := rfl
  have hInt2 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92569145983 : Int) * (92569145983 : Int) * (1421056571165856142990081 : Int) = (8569046788021965036289 : Int) * 1192080773759 * 1192080773759 := rfl
  have hBridge6 : (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) = N3.frac (8569046788021965036289) (1421056571165856142990081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P05LogY ^ 2) = (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) := pow_two q11EdgeS001G034082P05LogY
  have hBridge8 : (q11EdgeS001G034082P05LogY ^ 2) = N3.frac (8569046788021965036289) (1421056571165856142990081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P05LogH3 = N3.frac (200863038785371685072270216579367918748911816239855) (1399445432468386355537826711617049399020838219886773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P05LogH4 = N3.frac (15708743703916615258217492) (140684600545419758156018019) := rfl
  have hInt19 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140684600545419758156018019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (199920776066912336505403815945292771288691174269539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8569046788021965036289 : Int) * (15708743703916615258217492 : Int) * (199920776066912336505403815945292771288691174269539 : Int) = (134608959779906938123771519153592494317234567188 : Int) * 1421056571165856142990081 * 140684600545419758156018019 := rfl
  have hBridge23 : ((q11EdgeS001G034082P05LogY ^ 2) * q11EdgeS001G034082P05LogH4) = N3.frac (134608959779906938123771519153592494317234567188) (199920776066912336505403815945292771288691174269539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (199920776066912336505403815945292771288691174269539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1399445432468386355537826711617049399020838219886773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 199920776066912336505403815945292771288691174269539 + (134608959779906938123771519153592494317234567188 : Int) * 7) * (1399445432468386355537826711617049399020838219886773 : Int) = (200863038785371685072270216579367918748911816239855 : Int) * 7 * 199920776066912336505403815945292771288691174269539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082P05LogY ^ 2) * q11EdgeS001G034082P05LogH4)) = N3.frac (200863038785371685072270216579367918748911816239855) (1399445432468386355537826711617049399020838219886773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1399445432468386355537826711617049399020838219886773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1399445432468386355537826711617049399020838219886773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200863038785371685072270216579367918748911816239855 : Int) * 1399445432468386355537826711617049399020838219886773 = (200863038785371685072270216579367918748911816239855 : Int) * 1399445432468386355537826711617049399020838219886773 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082P05LogY ^ 2) * q11EdgeS001G034082P05LogH4)) = q11EdgeS001G034082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P05LogY ^ 2) 3 2 q11EdgeS001G034082P05LogH4 q11EdgeS001G034082P05LogH3 q11EdgeS001G034082P05LogH4_exact hBridge32
theorem q11EdgeS001G034082P05LogH2_exact : hsum (q11EdgeS001G034082P05LogY ^ 2) 2 4 = q11EdgeS001G034082P05LogH2 := by
  have hBridge1 : q11EdgeS001G034082P05LogY = N3.frac (92569145983) (1192080773759) := rfl
  have hInt2 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92569145983 : Int) * (92569145983 : Int) * (1421056571165856142990081 : Int) = (8569046788021965036289 : Int) * 1192080773759 * 1192080773759 := rfl
  have hBridge6 : (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) = N3.frac (8569046788021965036289) (1421056571165856142990081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P05LogY ^ 2) = (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) := pow_two q11EdgeS001G034082P05LogY
  have hBridge8 : (q11EdgeS001G034082P05LogY ^ 2) = N3.frac (8569046788021965036289) (1421056571165856142990081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P05LogH2 = N3.frac (1997297151683924405174516939475369101371362458923723228308194918766497589088) (9943455638986219010290316593607033944203802607537881692119506860967410493065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P05LogH3 = N3.frac (200863038785371685072270216579367918748911816239855) (1399445432468386355537826711617049399020838219886773) := rfl
  have hInt19 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1399445432468386355537826711617049399020838219886773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1988691127797243802058063318721406788840760521507576338423901372193482098613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8569046788021965036289 : Int) * (200863038785371685072270216579367918748911816239855 : Int) * (1988691127797243802058063318721406788840760521507576338423901372193482098613 : Int) = (1721204777336120623290724150792462506120387483229377976858709314603098095 : Int) * 1421056571165856142990081 * 1399445432468386355537826711617049399020838219886773 := rfl
  have hBridge23 : ((q11EdgeS001G034082P05LogY ^ 2) * q11EdgeS001G034082P05LogH3) = N3.frac (1721204777336120623290724150792462506120387483229377976858709314603098095) (1988691127797243802058063318721406788840760521507576338423901372193482098613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1988691127797243802058063318721406788840760521507576338423901372193482098613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9943455638986219010290316593607033944203802607537881692119506860967410493065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1988691127797243802058063318721406788840760521507576338423901372193482098613 + (1721204777336120623290724150792462506120387483229377976858709314603098095 : Int) * 5) * (9943455638986219010290316593607033944203802607537881692119506860967410493065 : Int) = (1997297151683924405174516939475369101371362458923723228308194918766497589088 : Int) * 5 * 1988691127797243802058063318721406788840760521507576338423901372193482098613 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082P05LogY ^ 2) * q11EdgeS001G034082P05LogH3)) = N3.frac (1997297151683924405174516939475369101371362458923723228308194918766497589088) (9943455638986219010290316593607033944203802607537881692119506860967410493065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9943455638986219010290316593607033944203802607537881692119506860967410493065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9943455638986219010290316593607033944203802607537881692119506860967410493065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1997297151683924405174516939475369101371362458923723228308194918766497589088 : Int) * 9943455638986219010290316593607033944203802607537881692119506860967410493065 = (1997297151683924405174516939475369101371362458923723228308194918766497589088 : Int) * 9943455638986219010290316593607033944203802607537881692119506860967410493065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082P05LogY ^ 2) * q11EdgeS001G034082P05LogH3)) = q11EdgeS001G034082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P05LogY ^ 2) 2 3 q11EdgeS001G034082P05LogH3 q11EdgeS001G034082P05LogH2 q11EdgeS001G034082P05LogH3_exact hBridge32
theorem q11EdgeS001G034082P05LogH1_exact : hsum (q11EdgeS001G034082P05LogY ^ 2) 1 5 = q11EdgeS001G034082P05LogH1 := by
  have hBridge1 : q11EdgeS001G034082P05LogY = N3.frac (92569145983) (1192080773759) := rfl
  have hInt2 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92569145983 : Int) * (92569145983 : Int) * (1421056571165856142990081 : Int) = (8569046788021965036289 : Int) * 1192080773759 * 1192080773759 := rfl
  have hBridge6 : (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) = N3.frac (8569046788021965036289) (1421056571165856142990081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P05LogY ^ 2) = (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) := pow_two q11EdgeS001G034082P05LogY
  have hBridge8 : (q11EdgeS001G034082P05LogY ^ 2) = N3.frac (8569046788021965036289) (1421056571165856142990081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P05LogH1 = N3.frac (4727185924701547053017611022607526290451291846903548286007291762808129676335359976655523550135177187) (14130212975877553503293396591732537092332352515992372646734042407838408752542326744638553403614288265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P05LogH2 = N3.frac (1997297151683924405174516939475369101371362458923723228308194918766497589088) (9943455638986219010290316593607033944203802607537881692119506860967410493065) := rfl
  have hInt19 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9943455638986219010290316593607033944203802607537881692119506860967410493065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14130212975877553503293396591732537092332352515992372646734042407838408752542326744638553403614288265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8569046788021965036289 : Int) * (1997297151683924405174516939475369101371362458923723228308194918766497589088 : Int) * (14130212975877553503293396591732537092332352515992372646734042407838408752542326744638553403614288265 : Int) = (17114932742362551919812158696680593007174341572757403762610960195326758821251061776005748930414432 : Int) * 1421056571165856142990081 * 9943455638986219010290316593607033944203802607537881692119506860967410493065 := rfl
  have hBridge23 : ((q11EdgeS001G034082P05LogY ^ 2) * q11EdgeS001G034082P05LogH2) = N3.frac (17114932742362551919812158696680593007174341572757403762610960195326758821251061776005748930414432) (14130212975877553503293396591732537092332352515992372646734042407838408752542326744638553403614288265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14130212975877553503293396591732537092332352515992372646734042407838408752542326744638553403614288265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14130212975877553503293396591732537092332352515992372646734042407838408752542326744638553403614288265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14130212975877553503293396591732537092332352515992372646734042407838408752542326744638553403614288265 + (17114932742362551919812158696680593007174341572757403762610960195326758821251061776005748930414432 : Int) * 3) * (14130212975877553503293396591732537092332352515992372646734042407838408752542326744638553403614288265 : Int) = (4727185924701547053017611022607526290451291846903548286007291762808129676335359976655523550135177187 : Int) * 3 * 14130212975877553503293396591732537092332352515992372646734042407838408752542326744638553403614288265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082P05LogY ^ 2) * q11EdgeS001G034082P05LogH2)) = N3.frac (4727185924701547053017611022607526290451291846903548286007291762808129676335359976655523550135177187) (14130212975877553503293396591732537092332352515992372646734042407838408752542326744638553403614288265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14130212975877553503293396591732537092332352515992372646734042407838408752542326744638553403614288265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14130212975877553503293396591732537092332352515992372646734042407838408752542326744638553403614288265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4727185924701547053017611022607526290451291846903548286007291762808129676335359976655523550135177187 : Int) * 14130212975877553503293396591732537092332352515992372646734042407838408752542326744638553403614288265 = (4727185924701547053017611022607526290451291846903548286007291762808129676335359976655523550135177187 : Int) * 14130212975877553503293396591732537092332352515992372646734042407838408752542326744638553403614288265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082P05LogY ^ 2) * q11EdgeS001G034082P05LogH2)) = q11EdgeS001G034082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P05LogY ^ 2) 1 4 q11EdgeS001G034082P05LogH2 q11EdgeS001G034082P05LogH1 q11EdgeS001G034082P05LogH2_exact hBridge32
theorem q11EdgeS001G034082P05LogH0_exact : hsum (q11EdgeS001G034082P05LogY ^ 2) 0 6 = q11EdgeS001G034082P05LogH0 := by
  have hBridge1 : q11EdgeS001G034082P05LogY = N3.frac (92569145983) (1192080773759) := rfl
  have hInt2 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92569145983 : Int) * (92569145983 : Int) * (1421056571165856142990081 : Int) = (8569046788021965036289 : Int) * 1192080773759 * 1192080773759 := rfl
  have hBridge6 : (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) = N3.frac (8569046788021965036289) (1421056571165856142990081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P05LogY ^ 2) = (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) := pow_two q11EdgeS001G034082P05LogY
  have hBridge8 : (q11EdgeS001G034082P05LogY ^ 2) = N3.frac (8569046788021965036289) (1421056571165856142990081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P05LogH0 = N3.frac (20120339478708290955510269194358399603811945205870161284887686648146369015641520539776086608901693859917061853746379669638508) (20079832001343844521066596849415177212435060347684627562522068793051314140263742852408417915835528546109357615112611769699465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P05LogH1 = N3.frac (4727185924701547053017611022607526290451291846903548286007291762808129676335359976655523550135177187) (14130212975877553503293396591732537092332352515992372646734042407838408752542326744638553403614288265) := rfl
  have hInt19 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14130212975877553503293396591732537092332352515992372646734042407838408752542326744638553403614288265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20079832001343844521066596849415177212435060347684627562522068793051314140263742852408417915835528546109357615112611769699465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8569046788021965036289 : Int) * (4727185924701547053017611022607526290451291846903548286007291762808129676335359976655523550135177187 : Int) * (20079832001343844521066596849415177212435060347684627562522068793051314140263742852408417915835528546109357615112611769699465 : Int) = (40507477364446434443672344943222391376884858185533722365617855095054875377777687367668693066165313807704238633767899939043 : Int) * 1421056571165856142990081 * 14130212975877553503293396591732537092332352515992372646734042407838408752542326744638553403614288265 := rfl
  have hBridge23 : ((q11EdgeS001G034082P05LogY ^ 2) * q11EdgeS001G034082P05LogH1) = N3.frac (40507477364446434443672344943222391376884858185533722365617855095054875377777687367668693066165313807704238633767899939043) (20079832001343844521066596849415177212435060347684627562522068793051314140263742852408417915835528546109357615112611769699465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20079832001343844521066596849415177212435060347684627562522068793051314140263742852408417915835528546109357615112611769699465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20079832001343844521066596849415177212435060347684627562522068793051314140263742852408417915835528546109357615112611769699465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20079832001343844521066596849415177212435060347684627562522068793051314140263742852408417915835528546109357615112611769699465 + (40507477364446434443672344943222391376884858185533722365617855095054875377777687367668693066165313807704238633767899939043 : Int) * 1) * (20079832001343844521066596849415177212435060347684627562522068793051314140263742852408417915835528546109357615112611769699465 : Int) = (20120339478708290955510269194358399603811945205870161284887686648146369015641520539776086608901693859917061853746379669638508 : Int) * 1 * 20079832001343844521066596849415177212435060347684627562522068793051314140263742852408417915835528546109357615112611769699465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082P05LogY ^ 2) * q11EdgeS001G034082P05LogH1)) = N3.frac (20120339478708290955510269194358399603811945205870161284887686648146369015641520539776086608901693859917061853746379669638508) (20079832001343844521066596849415177212435060347684627562522068793051314140263742852408417915835528546109357615112611769699465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20079832001343844521066596849415177212435060347684627562522068793051314140263742852408417915835528546109357615112611769699465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20079832001343844521066596849415177212435060347684627562522068793051314140263742852408417915835528546109357615112611769699465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20120339478708290955510269194358399603811945205870161284887686648146369015641520539776086608901693859917061853746379669638508 : Int) * 20079832001343844521066596849415177212435060347684627562522068793051314140263742852408417915835528546109357615112611769699465 = (20120339478708290955510269194358399603811945205870161284887686648146369015641520539776086608901693859917061853746379669638508 : Int) * 20079832001343844521066596849415177212435060347684627562522068793051314140263742852408417915835528546109357615112611769699465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082P05LogY ^ 2) * q11EdgeS001G034082P05LogH1)) = q11EdgeS001G034082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P05LogY ^ 2) 0 5 q11EdgeS001G034082P05LogH1 q11EdgeS001G034082P05LogH0 q11EdgeS001G034082P05LogH1_exact hBridge32
theorem q11EdgeS001G034082P05LogP0_exact : (q11EdgeS001G034082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G034082P05LogP0 := by
  have hBridge1 : q11EdgeS001G034082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G034082P05LogP1_exact : (q11EdgeS001G034082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G034082P05LogP1 := by
  have hBridge1 : q11EdgeS001G034082P05LogP1 = N3.frac (8569046788021965036289) (1421056571165856142990081) := rfl
  have hBridge2 : q11EdgeS001G034082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082P05LogY = N3.frac (92569145983) (1192080773759) := rfl
  have hInt4 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92569145983 : Int) * (92569145983 : Int) * (1421056571165856142990081 : Int) = (8569046788021965036289 : Int) * 1192080773759 * 1192080773759 := rfl
  have hBridge8 : (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) = N3.frac (8569046788021965036289) (1421056571165856142990081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P05LogY ^ 2) = (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) := pow_two q11EdgeS001G034082P05LogY
  have hBridge10 : (q11EdgeS001G034082P05LogY ^ 2) = N3.frac (8569046788021965036289) (1421056571165856142990081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8569046788021965036289 : Int) * (1421056571165856142990081 : Int) = (8569046788021965036289 : Int) * 1 * 1421056571165856142990081 := rfl
  have hBridge15 : (q11EdgeS001G034082P05LogP0 * (q11EdgeS001G034082P05LogY ^ 2)) = N3.frac (8569046788021965036289) (1421056571165856142990081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8569046788021965036289 : Int) * 1421056571165856142990081 = (8569046788021965036289 : Int) * 1421056571165856142990081 := rfl
  have hBridge19 : (q11EdgeS001G034082P05LogP0 * (q11EdgeS001G034082P05LogY ^ 2)) = q11EdgeS001G034082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P05LogY ^ 2) 0 q11EdgeS001G034082P05LogP0 q11EdgeS001G034082P05LogP1 q11EdgeS001G034082P05LogP0_exact hBridge19
theorem q11EdgeS001G034082P05LogP2_exact : (q11EdgeS001G034082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G034082P05LogP2 := by
  have hBridge1 : q11EdgeS001G034082P05LogP2 = N3.frac (73428562855309555791321600242283177086891521) (2019401778453659964701048645912048194835264386561) := rfl
  have hBridge2 : q11EdgeS001G034082P05LogP1 = N3.frac (8569046788021965036289) (1421056571165856142990081) := rfl
  have hBridge3 : q11EdgeS001G034082P05LogY = N3.frac (92569145983) (1192080773759) := rfl
  have hInt4 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92569145983 : Int) * (92569145983 : Int) * (1421056571165856142990081 : Int) = (8569046788021965036289 : Int) * 1192080773759 * 1192080773759 := rfl
  have hBridge8 : (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) = N3.frac (8569046788021965036289) (1421056571165856142990081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P05LogY ^ 2) = (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) := pow_two q11EdgeS001G034082P05LogY
  have hBridge10 : (q11EdgeS001G034082P05LogY ^ 2) = N3.frac (8569046788021965036289) (1421056571165856142990081) := hBridge9.trans hBridge8
  have hInt11 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2019401778453659964701048645912048194835264386561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8569046788021965036289 : Int) * (8569046788021965036289 : Int) * (2019401778453659964701048645912048194835264386561 : Int) = (73428562855309555791321600242283177086891521 : Int) * 1421056571165856142990081 * 1421056571165856142990081 := rfl
  have hBridge15 : (q11EdgeS001G034082P05LogP1 * (q11EdgeS001G034082P05LogY ^ 2)) = N3.frac (73428562855309555791321600242283177086891521) (2019401778453659964701048645912048194835264386561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2019401778453659964701048645912048194835264386561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2019401778453659964701048645912048194835264386561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73428562855309555791321600242283177086891521 : Int) * 2019401778453659964701048645912048194835264386561 = (73428562855309555791321600242283177086891521 : Int) * 2019401778453659964701048645912048194835264386561 := rfl
  have hBridge19 : (q11EdgeS001G034082P05LogP1 * (q11EdgeS001G034082P05LogY ^ 2)) = q11EdgeS001G034082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P05LogY ^ 2) 1 q11EdgeS001G034082P05LogP1 q11EdgeS001G034082P05LogP2 q11EdgeS001G034082P05LogP1_exact hBridge19
theorem q11EdgeS001G034082P05LogP3_exact : (q11EdgeS001G034082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G034082P05LogP3 := by
  have hBridge1 : q11EdgeS001G034082P05LogP3 = N3.frac (629212790684359318847097148680441529463454286106412333564971405569) (2869684167095589901959687328602318598615816048351481007826697506772701441) := rfl
  have hBridge2 : q11EdgeS001G034082P05LogP2 = N3.frac (73428562855309555791321600242283177086891521) (2019401778453659964701048645912048194835264386561) := rfl
  have hBridge3 : q11EdgeS001G034082P05LogY = N3.frac (92569145983) (1192080773759) := rfl
  have hInt4 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92569145983 : Int) * (92569145983 : Int) * (1421056571165856142990081 : Int) = (8569046788021965036289 : Int) * 1192080773759 * 1192080773759 := rfl
  have hBridge8 : (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) = N3.frac (8569046788021965036289) (1421056571165856142990081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P05LogY ^ 2) = (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) := pow_two q11EdgeS001G034082P05LogY
  have hBridge10 : (q11EdgeS001G034082P05LogY ^ 2) = N3.frac (8569046788021965036289) (1421056571165856142990081) := hBridge9.trans hBridge8
  have hInt11 : (2019401778453659964701048645912048194835264386561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2869684167095589901959687328602318598615816048351481007826697506772701441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73428562855309555791321600242283177086891521 : Int) * (8569046788021965036289 : Int) * (2869684167095589901959687328602318598615816048351481007826697506772701441 : Int) = (629212790684359318847097148680441529463454286106412333564971405569 : Int) * 2019401778453659964701048645912048194835264386561 * 1421056571165856142990081 := rfl
  have hBridge15 : (q11EdgeS001G034082P05LogP2 * (q11EdgeS001G034082P05LogY ^ 2)) = N3.frac (629212790684359318847097148680441529463454286106412333564971405569) (2869684167095589901959687328602318598615816048351481007826697506772701441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2869684167095589901959687328602318598615816048351481007826697506772701441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2869684167095589901959687328602318598615816048351481007826697506772701441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (629212790684359318847097148680441529463454286106412333564971405569 : Int) * 2869684167095589901959687328602318598615816048351481007826697506772701441 = (629212790684359318847097148680441529463454286106412333564971405569 : Int) * 2869684167095589901959687328602318598615816048351481007826697506772701441 := rfl
  have hBridge19 : (q11EdgeS001G034082P05LogP2 * (q11EdgeS001G034082P05LogY ^ 2)) = q11EdgeS001G034082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P05LogY ^ 2) 2 q11EdgeS001G034082P05LogP2 q11EdgeS001G034082P05LogP3 q11EdgeS001G034082P05LogP2_exact hBridge19
theorem q11EdgeS001G034082P05LogP4_exact : (q11EdgeS001G034082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G034082P05LogP4 := by
  have hBridge1 : q11EdgeS001G034082P05LogP4 = N3.frac (5391753842996146224785470598607287736983694640404193069232122747625236532034570421693441) (4077983542821804762855237111611121815968932905048303794151238790140954906938622437125123637406721) := rfl
  have hBridge2 : q11EdgeS001G034082P05LogP3 = N3.frac (629212790684359318847097148680441529463454286106412333564971405569) (2869684167095589901959687328602318598615816048351481007826697506772701441) := rfl
  have hBridge3 : q11EdgeS001G034082P05LogY = N3.frac (92569145983) (1192080773759) := rfl
  have hInt4 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92569145983 : Int) * (92569145983 : Int) * (1421056571165856142990081 : Int) = (8569046788021965036289 : Int) * 1192080773759 * 1192080773759 := rfl
  have hBridge8 : (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) = N3.frac (8569046788021965036289) (1421056571165856142990081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P05LogY ^ 2) = (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) := pow_two q11EdgeS001G034082P05LogY
  have hBridge10 : (q11EdgeS001G034082P05LogY ^ 2) = N3.frac (8569046788021965036289) (1421056571165856142990081) := hBridge9.trans hBridge8
  have hInt11 : (2869684167095589901959687328602318598615816048351481007826697506772701441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4077983542821804762855237111611121815968932905048303794151238790140954906938622437125123637406721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (629212790684359318847097148680441529463454286106412333564971405569 : Int) * (8569046788021965036289 : Int) * (4077983542821804762855237111611121815968932905048303794151238790140954906938622437125123637406721 : Int) = (5391753842996146224785470598607287736983694640404193069232122747625236532034570421693441 : Int) * 2869684167095589901959687328602318598615816048351481007826697506772701441 * 1421056571165856142990081 := rfl
  have hBridge15 : (q11EdgeS001G034082P05LogP3 * (q11EdgeS001G034082P05LogY ^ 2)) = N3.frac (5391753842996146224785470598607287736983694640404193069232122747625236532034570421693441) (4077983542821804762855237111611121815968932905048303794151238790140954906938622437125123637406721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4077983542821804762855237111611121815968932905048303794151238790140954906938622437125123637406721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4077983542821804762855237111611121815968932905048303794151238790140954906938622437125123637406721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5391753842996146224785470598607287736983694640404193069232122747625236532034570421693441 : Int) * 4077983542821804762855237111611121815968932905048303794151238790140954906938622437125123637406721 = (5391753842996146224785470598607287736983694640404193069232122747625236532034570421693441 : Int) * 4077983542821804762855237111611121815968932905048303794151238790140954906938622437125123637406721 := rfl
  have hBridge19 : (q11EdgeS001G034082P05LogP3 * (q11EdgeS001G034082P05LogY ^ 2)) = q11EdgeS001G034082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P05LogY ^ 2) 3 q11EdgeS001G034082P05LogP3 q11EdgeS001G034082P05LogP4 q11EdgeS001G034082P05LogP3_exact hBridge19
theorem q11EdgeS001G034082P05LogP5_exact : (q11EdgeS001G034082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G034082P05LogP5 := by
  have hBridge1 : q11EdgeS001G034082P05LogP5 = N3.frac (46202190950131213172699028382378779468930268994731077181813155963353213598087185485970333972032530464398280449) (5795045310633144161923981774722994866503624919966703481247350301024910285790401977607047017557151095558256165977665734401) := rfl
  have hBridge2 : q11EdgeS001G034082P05LogP4 = N3.frac (5391753842996146224785470598607287736983694640404193069232122747625236532034570421693441) (4077983542821804762855237111611121815968932905048303794151238790140954906938622437125123637406721) := rfl
  have hBridge3 : q11EdgeS001G034082P05LogY = N3.frac (92569145983) (1192080773759) := rfl
  have hInt4 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92569145983 : Int) * (92569145983 : Int) * (1421056571165856142990081 : Int) = (8569046788021965036289 : Int) * 1192080773759 * 1192080773759 := rfl
  have hBridge8 : (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) = N3.frac (8569046788021965036289) (1421056571165856142990081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P05LogY ^ 2) = (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) := pow_two q11EdgeS001G034082P05LogY
  have hBridge10 : (q11EdgeS001G034082P05LogY ^ 2) = N3.frac (8569046788021965036289) (1421056571165856142990081) := hBridge9.trans hBridge8
  have hInt11 : (4077983542821804762855237111611121815968932905048303794151238790140954906938622437125123637406721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5795045310633144161923981774722994866503624919966703481247350301024910285790401977607047017557151095558256165977665734401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5391753842996146224785470598607287736983694640404193069232122747625236532034570421693441 : Int) * (8569046788021965036289 : Int) * (5795045310633144161923981774722994866503624919966703481247350301024910285790401977607047017557151095558256165977665734401 : Int) = (46202190950131213172699028382378779468930268994731077181813155963353213598087185485970333972032530464398280449 : Int) * 4077983542821804762855237111611121815968932905048303794151238790140954906938622437125123637406721 * 1421056571165856142990081 := rfl
  have hBridge15 : (q11EdgeS001G034082P05LogP4 * (q11EdgeS001G034082P05LogY ^ 2)) = N3.frac (46202190950131213172699028382378779468930268994731077181813155963353213598087185485970333972032530464398280449) (5795045310633144161923981774722994866503624919966703481247350301024910285790401977607047017557151095558256165977665734401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5795045310633144161923981774722994866503624919966703481247350301024910285790401977607047017557151095558256165977665734401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5795045310633144161923981774722994866503624919966703481247350301024910285790401977607047017557151095558256165977665734401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46202190950131213172699028382378779468930268994731077181813155963353213598087185485970333972032530464398280449 : Int) * 5795045310633144161923981774722994866503624919966703481247350301024910285790401977607047017557151095558256165977665734401 = (46202190950131213172699028382378779468930268994731077181813155963353213598087185485970333972032530464398280449 : Int) * 5795045310633144161923981774722994866503624919966703481247350301024910285790401977607047017557151095558256165977665734401 := rfl
  have hBridge19 : (q11EdgeS001G034082P05LogP4 * (q11EdgeS001G034082P05LogY ^ 2)) = q11EdgeS001G034082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P05LogY ^ 2) 4 q11EdgeS001G034082P05LogP4 q11EdgeS001G034082P05LogP5 q11EdgeS001G034082P05LogP4_exact hBridge19
theorem q11EdgeS001G034082P05LogP6_exact : (q11EdgeS001G034082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G034082P05LogP6 := by
  have hBridge1 : q11EdgeS001G034082P05LogP6 = N3.frac (395908735960799373216910837937393644990091258184454907355075915784009486513719589823321062676517849493537377476965654064611484213761) (8235087218879109545366731427677862479259970834581646821898634093853485414375326758296246713506264123118706901374195948890262918911679808923476481) := rfl
  have hBridge2 : q11EdgeS001G034082P05LogP5 = N3.frac (46202190950131213172699028382378779468930268994731077181813155963353213598087185485970333972032530464398280449) (5795045310633144161923981774722994866503624919966703481247350301024910285790401977607047017557151095558256165977665734401) := rfl
  have hBridge3 : q11EdgeS001G034082P05LogY = N3.frac (92569145983) (1192080773759) := rfl
  have hInt4 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92569145983 : Int) * (92569145983 : Int) * (1421056571165856142990081 : Int) = (8569046788021965036289 : Int) * 1192080773759 * 1192080773759 := rfl
  have hBridge8 : (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) = N3.frac (8569046788021965036289) (1421056571165856142990081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P05LogY ^ 2) = (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) := pow_two q11EdgeS001G034082P05LogY
  have hBridge10 : (q11EdgeS001G034082P05LogY ^ 2) = N3.frac (8569046788021965036289) (1421056571165856142990081) := hBridge9.trans hBridge8
  have hInt11 : (5795045310633144161923981774722994866503624919966703481247350301024910285790401977607047017557151095558256165977665734401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8235087218879109545366731427677862479259970834581646821898634093853485414375326758296246713506264123118706901374195948890262918911679808923476481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46202190950131213172699028382378779468930268994731077181813155963353213598087185485970333972032530464398280449 : Int) * (8569046788021965036289 : Int) * (8235087218879109545366731427677862479259970834581646821898634093853485414375326758296246713506264123118706901374195948890262918911679808923476481 : Int) = (395908735960799373216910837937393644990091258184454907355075915784009486513719589823321062676517849493537377476965654064611484213761 : Int) * 5795045310633144161923981774722994866503624919966703481247350301024910285790401977607047017557151095558256165977665734401 * 1421056571165856142990081 := rfl
  have hBridge15 : (q11EdgeS001G034082P05LogP5 * (q11EdgeS001G034082P05LogY ^ 2)) = N3.frac (395908735960799373216910837937393644990091258184454907355075915784009486513719589823321062676517849493537377476965654064611484213761) (8235087218879109545366731427677862479259970834581646821898634093853485414375326758296246713506264123118706901374195948890262918911679808923476481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8235087218879109545366731427677862479259970834581646821898634093853485414375326758296246713506264123118706901374195948890262918911679808923476481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8235087218879109545366731427677862479259970834581646821898634093853485414375326758296246713506264123118706901374195948890262918911679808923476481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (395908735960799373216910837937393644990091258184454907355075915784009486513719589823321062676517849493537377476965654064611484213761 : Int) * 8235087218879109545366731427677862479259970834581646821898634093853485414375326758296246713506264123118706901374195948890262918911679808923476481 = (395908735960799373216910837937393644990091258184454907355075915784009486513719589823321062676517849493537377476965654064611484213761 : Int) * 8235087218879109545366731427677862479259970834581646821898634093853485414375326758296246713506264123118706901374195948890262918911679808923476481 := rfl
  have hBridge19 : (q11EdgeS001G034082P05LogP5 * (q11EdgeS001G034082P05LogY ^ 2)) = q11EdgeS001G034082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P05LogY ^ 2) 5 q11EdgeS001G034082P05LogP5 q11EdgeS001G034082P05LogP6 q11EdgeS001G034082P05LogP5_exact hBridge19
def q11EdgeS001G034082P05LogPositive : QI := ⟨((466614768435 : Rat) / 549755813888), ((116653692109 : Rat) / 137438953472)⟩
theorem q11EdgeS001G034082P05LogPositive_exact : logPos q11EdgeS001G034082P05LogArgument q11EdgeS001G034082P05LogK = q11EdgeS001G034082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G034082P05LogArgument q11EdgeS001G034082P05LogK q11EdgeS001G034082P05LogDown q11EdgeS001G034082P05LogUp q11EdgeS001G034082P05LogY q11EdgeS001G034082P05LogH0 q11EdgeS001G034082P05LogP6 q11EdgeS001G034082P05LogPositive
    q11EdgeS001G034082P05LogDown_exact q11EdgeS001G034082P05LogUp_exact q11EdgeS001G034082P05LogY_exact q11EdgeS001G034082P05LogH0_exact q11EdgeS001G034082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P05LogDown = N3.frac (642324959871) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G034082P05LogUp = N3.frac (1284649919743) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G034082P05LogY = N3.frac (92569145983) (1192080773759) := rfl
  have hBridge7 : q11EdgeS001G034082P05LogH0 = N3.frac (20120339478708290955510269194358399603811945205870161284887686648146369015641520539776086608901693859917061853746379669638508) (20079832001343844521066596849415177212435060347684627562522068793051314140263742852408417915835528546109357615112611769699465) := rfl
  have hBridge8 : q11EdgeS001G034082P05LogP6 = N3.frac (395908735960799373216910837937393644990091258184454907355075915784009486513719589823321062676517849493537377476965654064611484213761) (8235087218879109545366731427677862479259970834581646821898634093853485414375326758296246713506264123118706901374195948890262918911679808923476481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (642324959871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 642324959870 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G034082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1192080773759 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192080773758 rfl
  have hInt15 : (0 : Int) * 1192080773759 ≤ (92569145983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92569145983 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G034082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20079832001343844521066596849415177212435060347684627562522068793051314140263742852408417915835528546109357615112611769699465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23936781669112699704484861548219756058037691455807750388841045916334037802917380435832432565794255008228775334853881150342708548088338935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92569145983 : Int) * (20120339478708290955510269194358399603811945205870161284887686648146369015641520539776086608901693859917061853746379669638508 : Int) * (23936781669112699704484861548219756058037691455807750388841045916334037802917380435832432565794255008228775334853881150342708548088338935 : Int) = (1862522642432065905733068667308190492947517319041391948524523117091421189760307925242625519431872326214637251011889215096510359890313364 : Int) * 1192080773759 * 20079832001343844521066596849415177212435060347684627562522068793051314140263742852408417915835528546109357615112611769699465 := rfl
  have hBridge21 : (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogH0) = N3.frac (1862522642432065905733068667308190492947517319041391948524523117091421189760307925242625519431872326214637251011889215096510359890313364) (23936781669112699704484861548219756058037691455807750388841045916334037802917380435832432565794255008228775334853881150342708548088338935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (23936781669112699704484861548219756058037691455807750388841045916334037802917380435832432565794255008228775334853881150342708548088338935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23936781669112699704484861548219756058037691455807750388841045916334037802917380435832432565794255008228775334853881150342708548088338935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1862522642432065905733068667308190492947517319041391948524523117091421189760307925242625519431872326214637251011889215096510359890313364 : Int) * (23936781669112699704484861548219756058037691455807750388841045916334037802917380435832432565794255008228775334853881150342708548088338935 : Int) = (3725045284864131811466137334616380985895034638082783897049046234182842379520615850485251038863744652429274502023778430193020719780626728 : Int) * 1 * 23936781669112699704484861548219756058037691455807750388841045916334037802917380435832432565794255008228775334853881150342708548088338935 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogH0)) = N3.frac (3725045284864131811466137334616380985895034638082783897049046234182842379520615850485251038863744652429274502023778430193020719780626728) (23936781669112699704484861548219756058037691455807750388841045916334037802917380435832432565794255008228775334853881150342708548088338935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8235087218879109545366731427677862479259970834581646821898634093853485414375326758296246713506264123118706901374195948890262918911679808923476481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9816889143854260299521695913722969052871420122203862538509386996066080718747560263668246954782108131780769763197684807149587837757181140803955116290718462079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92569145983 : Int) * (395908735960799373216910837937393644990091258184454907355075915784009486513719589823321062676517849493537377476965654064611484213761 : Int) * (9816889143854260299521695913722969052871420122203862538509386996066080718747560263668246954782108131780769763197684807149587837757181140803955116290718462079 : Int) = (36648933575100238944691119681321446937624234267368949860232762864257388054145378442681888628781273515872484110732209850984097796361941986472063 : Int) * 1192080773759 * 8235087218879109545366731427677862479259970834581646821898634093853485414375326758296246713506264123118706901374195948890262918911679808923476481 := rfl
  have hBridge31 : (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogP6) = N3.frac (36648933575100238944691119681321446937624234267368949860232762864257388054145378442681888628781273515872484110732209850984097796361941986472063) (9816889143854260299521695913722969052871420122203862538509386996066080718747560263668246954782108131780769763197684807149587837757181140803955116290718462079) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1192080773759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (92569145983 : Int) * (92569145983 : Int) * (1421056571165856142990081 : Int) = (8569046788021965036289 : Int) * 1192080773759 * 1192080773759 := rfl
  have hBridge36 : (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) = N3.frac (8569046788021965036289) (1421056571165856142990081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G034082P05LogY ^ 2) = (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogY) := pow_two q11EdgeS001G034082P05LogY
  have hBridge38 : (q11EdgeS001G034082P05LogY ^ 2) = N3.frac (8569046788021965036289) (1421056571165856142990081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1421056571165856142990081 - (8569046788021965036289 : Int) * 1) * (1421056571165856142990081 : Int) = (1412487524377834177953792 : Int) * 1 * 1421056571165856142990081 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G034082P05LogY ^ 2)) = N3.frac (1412487524377834177953792) (1421056571165856142990081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9816889143854260299521695913722969052871420122203862538509386996066080718747560263668246954782108131780769763197684807149587837757181140803955116290718462079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1421056571165856142990081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9757692779618389237331009482991702969948698849702423585292082315538224715629417479180157221888749477361044938654058042426782058418307751208208391428875747328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1412487524377834177953792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (36648933575100238944691119681321446937624234267368949860232762864257388054145378442681888628781273515872484110732209850984097796361941986472063 : Int) * 1421056571165856142990081 * (9757692779618389237331009482991702969948698849702423585292082315538224715629417479180157221888749477361044938654058042426782058418307751208208391428875747328 : Int) = (36648933575100238944691119681321446937624234267368949860232762864257388054145378442681888628781273515872484110732209850984097796361941986472063 : Int) * 9816889143854260299521695913722969052871420122203862538509386996066080718747560263668246954782108131780769763197684807149587837757181140803955116290718462079 * (1412487524377834177953792 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogP6) / ((1 : Rat) - (q11EdgeS001G034082P05LogY ^ 2))) = N3.frac (36648933575100238944691119681321446937624234267368949860232762864257388054145378442681888628781273515872484110732209850984097796361941986472063) (9757692779618389237331009482991702969948698849702423585292082315538224715629417479180157221888749477361044938654058042426782058418307751208208391428875747328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9757692779618389237331009482991702969948698849702423585292082315538224715629417479180157221888749477361044938654058042426782058418307751208208391428875747328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4878846389809194618665504741495851484974349424851211792646041157769112357814708739590078610944374738680522469327029021213391029209153875604104195714437873664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (36648933575100238944691119681321446937624234267368949860232762864257388054145378442681888628781273515872484110732209850984097796361941986472063 : Int) * (4878846389809194618665504741495851484974349424851211792646041157769112357814708739590078610944374738680522469327029021213391029209153875604104195714437873664 : Int) = (36648933575100238944691119681321446937624234267368949860232762864257388054145378442681888628781273515872484110732209850984097796361941986472063 : Int) * 1 * 9757692779618389237331009482991702969948698849702423585292082315538224715629417479180157221888749477361044938654058042426782058418307751208208391428875747328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogP6) / ((1 : Rat) - (q11EdgeS001G034082P05LogY ^ 2)))) = N3.frac (36648933575100238944691119681321446937624234267368949860232762864257388054145378442681888628781273515872484110732209850984097796361941986472063) (4878846389809194618665504741495851484974349424851211792646041157769112357814708739590078610944374738680522469327029021213391029209153875604104195714437873664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G034082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G034082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G034082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G034082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1284649919743 : Int) * 549755813888 - (642324959871 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G034082P05LogUp - q11EdgeS001G034082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1284649919742 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (642324959871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1284649919742 : Int) = (1 : Int) * 1099511627776 * (642324959871 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G034082P05LogUp - q11EdgeS001G034082P05LogDown) / q11EdgeS001G034082P05LogDown) = N3.frac (1) (1284649919742) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (23936781669112699704484861548219756058037691455807750388841045916334037802917380435832432565794255008228775334853881150342708548088338935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4878846389809194618665504741495851484974349424851211792646041157769112357814708739590078610944374738680522469327029021213391029209153875604104195714437873664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (805009654318517112079808282346815495020767655100449945786596791031903539039426942032362970805821831882286207438959788500209519819510389474677192292882249154560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3725045284864131811466137334616380985895034638082783897049046234182842379520615850485251038863744652429274502023778430193020719780626728 : Int) * 4878846389809194618665504741495851484974349424851211792646041157769112357814708739590078610944374738680522469327029021213391029209153875604104195714437873664 - (36648933575100238944691119681321446937624234267368949860232762864257388054145378442681888628781273515872484110732209850984097796361941986472063 : Int) * 23936781669112699704484861548219756058037691455807750388841045916334037802917380435832432565794255008228775334853881150342708548088338935) * (805009654318517112079808282346815495020767655100449945786596791031903539039426942032362970805821831882286207438959788500209519819510389474677192292882249154560 : Int) = (125275714109828753922025044788245760263424495795119906475992946290394036051102883564011103670939232908651800166741178794812405899665799088003214819550479351333 : Int) * 23936781669112699704484861548219756058037691455807750388841045916334037802917380435832432565794255008228775334853881150342708548088338935 * 4878846389809194618665504741495851484974349424851211792646041157769112357814708739590078610944374738680522469327029021213391029209153875604104195714437873664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogP6) / ((1 : Rat) - (q11EdgeS001G034082P05LogY ^ 2))))) = N3.frac (125275714109828753922025044788245760263424495795119906475992946290394036051102883564011103670939232908651800166741178794812405899665799088003214819550479351333) (805009654318517112079808282346815495020767655100449945786596791031903539039426942032362970805821831882286207438959788500209519819510389474677192292882249154560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G034082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (805009654318517112079808282346815495020767655100449945786596791031903539039426942032362970805821831882286207438959788500209519819510389474677192292882249154560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (76771703178264342506390407786065625669552579412503237322482756713095048812811559870945260124761756122807141059776285982151939374877013156383246640480256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((125275714109828753922025044788245760263424495795119906475992946290394036051102883564011103670939232908651800166741178794812405899665799088003214819550479351333 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 805009654318517112079808282346815495020767655100449945786596791031903539039426942032362970805821831882286207438959788500209519819510389474677192292882249154560) * (76771703178264342506390407786065625669552579412503237322482756713095048812811559870945260124761756122807141059776285982151939374877013156383246640480256000000000000000000000 : Int) = (65161312706398495856565701030132505385789922583315198002358663263378532388122567666597006191262680986005003002572220256127247799309180496000493154098877425146523173370073877 : Int) * 805009654318517112079808282346815495020767655100449945786596791031903539039426942032362970805821831882286207438959788500209519819510389474677192292882249154560 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogP6) / ((1 : Rat) - (q11EdgeS001G034082P05LogY ^ 2))))) + ((q11EdgeS001G034082P05LogK : Rat) * L2.lo)) = N3.frac (65161312706398495856565701030132505385789922583315198002358663263378532388122567666597006191262680986005003002572220256127247799309180496000493154098877425146523173370073877) (76771703178264342506390407786065625669552579412503237322482756713095048812811559870945260124761756122807141059776285982151939374877013156383246640480256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (23936781669112699704484861548219756058037691455807750388841045916334037802917380435832432565794255008228775334853881150342708548088338935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4878846389809194618665504741495851484974349424851211792646041157769112357814708739590078610944374738680522469327029021213391029209153875604104195714437873664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (805009654318517112079808282346815495020767655100449945786596791031903539039426942032362970805821831882286207438959788500209519819510389474677192292882249154560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3725045284864131811466137334616380985895034638082783897049046234182842379520615850485251038863744652429274502023778430193020719780626728 : Int) * 4878846389809194618665504741495851484974349424851211792646041157769112357814708739590078610944374738680522469327029021213391029209153875604104195714437873664 + (36648933575100238944691119681321446937624234267368949860232762864257388054145378442681888628781273515872484110732209850984097796361941986472063 : Int) * 23936781669112699704484861548219756058037691455807750388841045916334037802917380435832432565794255008228775334853881150342708548088338935) * (805009654318517112079808282346815495020767655100449945786596791031903539039426942032362970805821831882286207438959788500209519819510389474677192292882249154560 : Int) = (125275714109840848070104827867097508332919331872609322473301178043847912862848088502068971645825317931899297987001416714568947528916623840276014260406015132123 : Int) * 23936781669112699704484861548219756058037691455807750388841045916334037802917380435832432565794255008228775334853881150342708548088338935 * 4878846389809194618665504741495851484974349424851211792646041157769112357814708739590078610944374738680522469327029021213391029209153875604104195714437873664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogP6) / ((1 : Rat) - (q11EdgeS001G034082P05LogY ^ 2))))) = N3.frac (125275714109840848070104827867097508332919331872609322473301178043847912862848088502068971645825317931899297987001416714568947528916623840276014260406015132123) (805009654318517112079808282346815495020767655100449945786596791031903539039426942032362970805821831882286207438959788500209519819510389474677192292882249154560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (805009654318517112079808282346815495020767655100449945786596791031903539039426942032362970805821831882286207438959788500209519819510389474677192292882249154560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1284649919742 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (805009654318517112079808282346815495020767655100449945786596791031903539039426942032362970805821831882286207438959788500209519819510389474677192292882249154560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((125275714109840848070104827867097508332919331872609322473301178043847912862848088502068971645825317931899297987001416714568947528916623840276014260406015132123 : Int) * 1284649919742 + (1 : Int) * 805009654318517112079808282346815495020767655100449945786596791031903539039426942032362970805821831882286207438959788500209519819510389474677192292882249154560) * (805009654318517112079808282346815495020767655100449945786596791031903539039426942032362970805821831882286207438959788500209519819510389474677192292882249154560 : Int) = (125275714110467485445741133168851604149310596051141100074752045348584848942409774107098505161173983985422874023725389596545809203457684670179856144107582947803 : Int) * 805009654318517112079808282346815495020767655100449945786596791031903539039426942032362970805821831882286207438959788500209519819510389474677192292882249154560 * 1284649919742 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogP6) / ((1 : Rat) - (q11EdgeS001G034082P05LogY ^ 2))))) + ((q11EdgeS001G034082P05LogUp - q11EdgeS001G034082P05LogDown) / q11EdgeS001G034082P05LogDown)) = N3.frac (125275714110467485445741133168851604149310596051141100074752045348584848942409774107098505161173983985422874023725389596545809203457684670179856144107582947803) (805009654318517112079808282346815495020767655100449945786596791031903539039426942032362970805821831882286207438959788500209519819510389474677192292882249154560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G034082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (805009654318517112079808282346815495020767655100449945786596791031903539039426942032362970805821831882286207438959788500209519819510389474677192292882249154560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (76771703178264342506390407786065625669552579412503237322482756713095048812811559870945260124761756122807141059776285982151939374877013156383246640480256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((125275714110467485445741133168851604149310596051141100074752045348584848942409774107098505161173983985422874023725389596545809203457684670179856144107582947803 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 805009654318517112079808282346815495020767655100449945786596791031903539039426942032362970805821831882286207438959788500209519819510389474677192292882249154560) * (76771703178264342506390407786065625669552579412503237322482756713095048812811559870945260124761756122807141059776285982151939374877013156383246640480256000000000000000000000 : Int) = (65161312706459410041567179037918718402105946270522230119609093057050260792844160315496018282830118922673726760105296793604330005198962960092447465887113469643505480069147883 : Int) * 805009654318517112079808282346815495020767655100449945786596791031903539039426942032362970805821831882286207438959788500209519819510389474677192292882249154560 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogP6) / ((1 : Rat) - (q11EdgeS001G034082P05LogY ^ 2))))) + ((q11EdgeS001G034082P05LogUp - q11EdgeS001G034082P05LogDown) / q11EdgeS001G034082P05LogDown)) + ((q11EdgeS001G034082P05LogK : Rat) * L2.hi)) = N3.frac (65161312706459410041567179037918718402105946270522230119609093057050260792844160315496018282830118922673726760105296793604330005198962960092447465887113469643505480069147883) (76771703178264342506390407786065625669552579412503237322482756713095048812811559870945260124761756122807141059776285982151939374877013156383246640480256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (76771703178264342506390407786065625669552579412503237322482756713095048812811559870945260124761756122807141059776285982151939374877013156383246640480256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (933229536870 : Int) * 76771703178264342506390407786065625669552579412503237322482756713095048812811559870945260124761756122807141059776285982151939374877013156383246640480256000000000000000000000 ≤ (65161312706398495856565701030132505385789922583315198002358663263378532388122567666597006191262680986005003002572220256127247799309180496000493154098877425146523173370073877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60422742096770083131085138675627293913623480216835446170206487448405642756258264610488274148970431094165055880542396816558514317659139039628422918114569659034984145645207552 rfl
  have hInt114 : (65161312706398495856565701030132505385789922583315198002358663263378532388122567666597006191262680986005003002572220256127247799309180496000493154098877425146523173370073877 : Int) * 1099511627776 < ((933229536870 : Int)+1) * 76771703178264342506390407786065625669552579412503237322482756713095048812811559870945260124761756122807141059776285982151939374877013156383246640480256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16348961081494259375305269110438331755929099195667791152276269264689406056553295260456985975791325028642085179233889165593425057217874116754823722365686340965015854354792447 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogP6) / ((1 : Rat) - (q11EdgeS001G034082P05LogY ^ 2))))) + ((q11EdgeS001G034082P05LogK : Rat) * L2.lo))) = N3.frac (933229536870) 1099511627776 := root129_rdn_cert (933229536870 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (76771703178264342506390407786065625669552579412503237322482756713095048812811559870945260124761756122807141059776285982151939374877013156383246640480256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((933229536872 : Int)-1) * 76771703178264342506390407786065625669552579412503237322482756713095048812811559870945260124761756122807141059776285982151939374877013156383246640480256000000000000000000000 < (65161312706459410041567179037918718402105946270522230119609093057050260792844160315496018282830118922673726760105296793604330005198962960092447465887113469643505480069147883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50626893624129229931579406669871719396848251156263960723333652802124651429595143777163063048691932485034040703386635327246066483067080982550414970226896817605113874594398207 rfl
  have hInt118 : (65161312706459410041567179037918718402105946270522230119609093057050260792844160315496018282830118922673726760105296793604330005198962960092447465887113469643505480069147883 : Int) * 1099511627776 ≤ (933229536872 : Int) * 76771703178264342506390407786065625669552579412503237322482756713095048812811559870945260124761756122807141059776285982151939374877013156383246640480256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26144809554135112574811001116193906272704328256239276599149103910970397383216416093782197076069823637773100356389650654905872891809932173832831670253359182394886125405601792 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogP6) / ((1 : Rat) - (q11EdgeS001G034082P05LogY ^ 2))))) + ((q11EdgeS001G034082P05LogUp - q11EdgeS001G034082P05LogDown) / q11EdgeS001G034082P05LogDown)) + ((q11EdgeS001G034082P05LogK : Rat) * L2.hi))) = N3.frac (933229536872) 1099511627776 := root129_rup_cert (933229536872 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G034082P05LogPositive.lo = N3.frac (466614768435) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G034082P05LogPositive.hi = N3.frac (116653692109) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (933229536870 : Int) * 549755813888 = (466614768435 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogP6) / ((1 : Rat) - (q11EdgeS001G034082P05LogY ^ 2))))) + ((q11EdgeS001G034082P05LogK : Rat) * L2.lo))) = q11EdgeS001G034082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (933229536872 : Int) * 137438953472 = (116653692109 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G034082P05LogY * q11EdgeS001G034082P05LogP6) / ((1 : Rat) - (q11EdgeS001G034082P05LogY ^ 2))))) + ((q11EdgeS001G034082P05LogUp - q11EdgeS001G034082P05LogDown) / q11EdgeS001G034082P05LogDown)) + ((q11EdgeS001G034082P05LogK : Rat) * L2.hi))) = q11EdgeS001G034082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G034082P05LogValue : QI := ⟨((466614768435 : Rat) / 549755813888), ((116653692109 : Rat) / 137438953472)⟩
theorem q11EdgeS001G034082P05LogValue_exact : logI q11EdgeS001G034082P05LogArgument = q11EdgeS001G034082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G034082P05LogArgument q11EdgeS001G034082P05LogK q11EdgeS001G034082P05LogPositive q11EdgeS001G034082P05LogValue q11EdgeS001G034082P05LogK_exact q11EdgeS001G034082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P05LogArgument = N3.frac (23520822846644842531663838242769373328729) (10065550862267986840708182519556506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10065550862267986840708182519556506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10065550862267986840708182519556506249999 rfl
  have hInt7 : (0 : Int) * 10065550862267986840708182519556506250000 < (23520822846644842531663838242769373328729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23520822846644842531663838242769373328728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G034082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082P05LogPositive.lo = N3.frac (466614768435) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G034082P05LogPositive.hi = N3.frac (116653692109) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G034082P05LogValue.lo = N3.frac (466614768435) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G034082P05LogValue.hi = N3.frac (116653692109) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (466614768435 : Int) * 549755813888 = (466614768435 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G034082P05LogPositive.lo = q11EdgeS001G034082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (116653692109 : Int) * 137438953472 = (116653692109 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G034082P05LogPositive.hi = q11EdgeS001G034082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G034082P05AtanMagnitude : Rat := ((11754195010178718329 : Rat) / 1007653815000000000)
def q11EdgeS001G034082P05AtanReduced : Rat := ((1007653815000000000 : Rat) / 11754195010178718329)
def q11EdgeS001G034082P05AtanRatio : Rat := ((1007653815000000000 : Rat) / 11754195010178718329)
def q11EdgeS001G034082P05AtanDown : Rat := ((47129007363 : Rat) / 549755813888)
def q11EdgeS001G034082P05AtanUp : Rat := ((94258014727 : Rat) / 1099511627776)
def q11EdgeS001G034082P05AtanIndex : Nat := 0
theorem q11EdgeS001G034082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G034082P05AtanArgument = q11EdgeS001G034082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G034082P05AtanArgument = N3.frac (11754195010178718329) (1007653815000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1007653815000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007653814999999999 rfl
  have hInt5 : (0 : Int) * 1007653815000000000 ≤ (11754195010178718329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11754195010178718329 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G034082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G034082P05AtanMagnitude = N3.frac (11754195010178718329) (1007653815000000000) := rfl
  have hInt8 : (1007653815000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1007653815000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11754195010178718329 : Int) * 1007653815000000000 = (11754195010178718329 : Int) * 1007653815000000000 := rfl
  have hBridge11 : q11EdgeS001G034082P05AtanArgument = q11EdgeS001G034082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G034082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G034082P05AtanMagnitude = q11EdgeS001G034082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G034082P05AtanMagnitude = N3.frac (11754195010178718329) (1007653815000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1007653815000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007653814999999999 rfl
  have hInt5 : (1 : Int) * 1007653815000000000 < (11754195010178718329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10746541195178718328 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G034082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1007653815000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11754195010178718329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11754195010178718329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1007653815000000000 * (11754195010178718329 : Int) = (1007653815000000000 : Int) * 1 * (11754195010178718329 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G034082P05AtanMagnitude) = N3.frac (1007653815000000000) (11754195010178718329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G034082P05AtanReduced = N3.frac (1007653815000000000) (11754195010178718329) := rfl
  have hInt14 : (11754195010178718329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11754195010178718329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1007653815000000000 : Int) * 11754195010178718329 = (1007653815000000000 : Int) * 11754195010178718329 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G034082P05AtanMagnitude) = q11EdgeS001G034082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G034082P05AtanIndex_exact : atIdx q11EdgeS001G034082P05AtanReduced = q11EdgeS001G034082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G034082P05AtanReduced = N3.frac (1007653815000000000) (11754195010178718329) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (11754195010178718329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11754195010178718328 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1007653815000000000 : Int) * 8 < (1 : Int) * 11754195010178718329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3692964490178718328 rfl
  have hBridge13 : q11EdgeS001G034082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G034082P05AtanIndex]
theorem q11EdgeS001G034082P05AtanRatio_exact : (q11EdgeS001G034082P05AtanReduced - (q11EdgeS001G034082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G034082P05AtanReduced * ((q11EdgeS001G034082P05AtanIndex : Rat) / 4)) = q11EdgeS001G034082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G034082P05AtanReduced = N3.frac (1007653815000000000) (11754195010178718329) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G034082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G034082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G034082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G034082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11754195010178718329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11754195010178718329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1007653815000000000 : Int) * 1 - (0 : Int) * 11754195010178718329) * (11754195010178718329 : Int) = (1007653815000000000 : Int) * 11754195010178718329 * 1 := rfl
  have hBridge16 : (q11EdgeS001G034082P05AtanReduced - ((q11EdgeS001G034082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1007653815000000000) (11754195010178718329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11754195010178718329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1007653815000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 11754195010178718329 * 1 := rfl
  have hBridge22 : (q11EdgeS001G034082P05AtanReduced * ((q11EdgeS001G034082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G034082P05AtanReduced * ((q11EdgeS001G034082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (11754195010178718329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11754195010178718329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1007653815000000000 : Int) * 1 * (11754195010178718329 : Int) = (1007653815000000000 : Int) * 11754195010178718329 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082P05AtanReduced - ((q11EdgeS001G034082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082P05AtanReduced * ((q11EdgeS001G034082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1007653815000000000) (11754195010178718329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G034082P05AtanRatio = N3.frac (1007653815000000000) (11754195010178718329) := rfl
  have hInt35 : (11754195010178718329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11754195010178718329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1007653815000000000 : Int) * 11754195010178718329 = (1007653815000000000 : Int) * 11754195010178718329 := rfl
  have hBridge38 : ((q11EdgeS001G034082P05AtanReduced - ((q11EdgeS001G034082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082P05AtanReduced * ((q11EdgeS001G034082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G034082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G034082P05AtanDown_exact : rdn q11EdgeS001G034082P05AtanRatio = q11EdgeS001G034082P05AtanDown := by
  have hBridge1 : q11EdgeS001G034082P05AtanRatio = N3.frac (1007653815000000000) (11754195010178718329) := rfl
  have hInt2 : 0 < (11754195010178718329 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (94258014726 : Int) * 11754195010178718329 ≤ (1007653815000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3645013293311887146 rfl
  have hInt4 : (1007653815000000000 : Int) * 1099511627776 < ((94258014726 : Int)+1) * 11754195010178718329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8109181716866831182 rfl
  have hBridge5 : (rdn q11EdgeS001G034082P05AtanRatio) = N3.frac (94258014726) 1099511627776 := root129_rdn_cert (94258014726 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082P05AtanDown = N3.frac (47129007363) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94258014726 : Int) * 549755813888 = (47129007363 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G034082P05AtanRatio) = q11EdgeS001G034082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G034082P05AtanUp_exact : rup q11EdgeS001G034082P05AtanRatio = q11EdgeS001G034082P05AtanUp := by
  have hBridge1 : q11EdgeS001G034082P05AtanRatio = N3.frac (1007653815000000000) (11754195010178718329) := rfl
  have hInt2 : 0 < (11754195010178718329 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((94258014727 : Int)-1) * 11754195010178718329 < (1007653815000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3645013293311887145 rfl
  have hInt4 : (1007653815000000000 : Int) * 1099511627776 ≤ (94258014727 : Int) * 11754195010178718329 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8109181716866831183 rfl
  have hBridge5 : (rup q11EdgeS001G034082P05AtanRatio) = N3.frac (94258014727) 1099511627776 := root129_rup_cert (94258014727 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082P05AtanUp = N3.frac (94258014727) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94258014727 : Int) * 1099511627776 = (94258014727 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G034082P05AtanRatio) = q11EdgeS001G034082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G034082P05AtanH0 : Rat := ((968497521018874628628690852973321111420410108339991198469826656020424911964998451890099224252100681638821160993119868133 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G034082P05AtanH1 : Rat := ((3198233481310466417737342741727768919844407469865876828558158539829692343761703637731694208121609 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G034082P05AtanH2 : Rat := ((2114642446795994450264391288718314356079688798555428487208277521961553493 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G034082P05AtanH3 : Rat := ((999073570854512705482663253154237550737642882615 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G034082P05AtanH4 : Rat := ((3304555713925034856518063 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G034082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082P05AtanP1 : Rat := ((2221143335021708213769 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G034082P05AtanP2 : Rat := ((4933477714711356333656010405775040601185361 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G034082P05AtanP3 : Rat := ((10957961144509257558165635414900813703877510698214121091381435609 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G034082P05AtanP4 : Rat := ((24339202361553587034115378791519040609540580415545309131433218232848175802718280700321 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G034082P05AtanP5 : Rat := ((54060857105109370693999346118068194914092101819805692748338524096821543769862280678224223119261715294919849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G034082P05AtanP6 : Rat := ((120076912444574637805594048845655695899993814221717855379888801017616132429512138321937773345553838786765667262636151961813200881 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G034082P05AtanH6_exact : hsum (-q11EdgeS001G034082P05AtanDown ^ 2) 6 0 = q11EdgeS001G034082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G034082P05AtanDown = N3.frac (47129007363) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47129007363 : Int) * (47129007363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2221143335021708213769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P05AtanDown ^ 2) = (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) := pow_two q11EdgeS001G034082P05AtanDown
  have hBridge8 : (q11EdgeS001G034082P05AtanDown ^ 2) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P05AtanDown ^ 2)) = N3.frac (-2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G034082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G034082P05AtanH5_exact : hsum (-q11EdgeS001G034082P05AtanDown ^ 2) 5 1 = q11EdgeS001G034082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G034082P05AtanDown = N3.frac (47129007363) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47129007363 : Int) * (47129007363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2221143335021708213769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P05AtanDown ^ 2) = (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) := pow_two q11EdgeS001G034082P05AtanDown
  have hBridge8 : (q11EdgeS001G034082P05AtanDown ^ 2) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P05AtanDown ^ 2)) = N3.frac (-2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2221143335021708213769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P05AtanDown ^ 2)) * q11EdgeS001G034082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082P05AtanDown ^ 2)) * q11EdgeS001G034082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082P05AtanDown ^ 2)) * q11EdgeS001G034082P05AtanH6)) = q11EdgeS001G034082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P05AtanDown ^ 2) 5 0 q11EdgeS001G034082P05AtanH6 q11EdgeS001G034082P05AtanH5 q11EdgeS001G034082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f494f9c5accfedcd : q11EdgeS001G034082P05AtanH4 = N3.frac (3304555713925034856518063) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G034082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P05AtanH4_exact : hsum (-q11EdgeS001G034082P05AtanDown ^ 2) 4 2 = q11EdgeS001G034082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G034082P05AtanDown = N3.frac (47129007363) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47129007363 : Int) * (47129007363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2221143335021708213769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P05AtanDown ^ 2) = (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) := pow_two q11EdgeS001G034082P05AtanDown
  have hBridge8 : (q11EdgeS001G034082P05AtanDown ^ 2) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P05AtanDown ^ 2)) = N3.frac (-2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P05AtanH4 = N3.frac (3304555713925034856518063) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f494f9c5accfedcd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2221143335021708213769 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2221143335021708213769 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P05AtanDown ^ 2)) * q11EdgeS001G034082P05AtanH5) = N3.frac (-2221143335021708213769) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2221143335021708213769 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3304555713925034856518063 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082P05AtanDown ^ 2)) * q11EdgeS001G034082P05AtanH5)) = N3.frac (3304555713925034856518063) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3304555713925034856518063 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3304555713925034856518063 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082P05AtanDown ^ 2)) * q11EdgeS001G034082P05AtanH5)) = q11EdgeS001G034082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P05AtanDown ^ 2) 4 1 q11EdgeS001G034082P05AtanH5 q11EdgeS001G034082P05AtanH4 q11EdgeS001G034082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d15c72ec72cdbd7c : q11EdgeS001G034082P05AtanH3 = N3.frac (999073570854512705482663253154237550737642882615) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G034082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P05AtanH3_exact : hsum (-q11EdgeS001G034082P05AtanDown ^ 2) 3 3 = q11EdgeS001G034082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G034082P05AtanDown = N3.frac (47129007363) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47129007363 : Int) * (47129007363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2221143335021708213769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P05AtanDown ^ 2) = (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) := pow_two q11EdgeS001G034082P05AtanDown
  have hBridge8 : (q11EdgeS001G034082P05AtanDown ^ 2) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P05AtanDown ^ 2)) = N3.frac (-2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P05AtanH3 = N3.frac (999073570854512705482663253154237550737642882615) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d15c72ec72cdbd7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P05AtanH4 = N3.frac (3304555713925034856518063) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f494f9c5accfedcd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2221143335021708213769 : Int) * (3304555713925034856518063 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-815543544354721540338581334029575039401534383 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P05AtanDown ^ 2)) * q11EdgeS001G034082P05AtanH4) = N3.frac (-815543544354721540338581334029575039401534383) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-815543544354721540338581334029575039401534383 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (999073570854512705482663253154237550737642882615 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082P05AtanDown ^ 2)) * q11EdgeS001G034082P05AtanH4)) = N3.frac (999073570854512705482663253154237550737642882615) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (999073570854512705482663253154237550737642882615 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (999073570854512705482663253154237550737642882615 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082P05AtanDown ^ 2)) * q11EdgeS001G034082P05AtanH4)) = q11EdgeS001G034082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P05AtanDown ^ 2) 3 2 q11EdgeS001G034082P05AtanH4 q11EdgeS001G034082P05AtanH3 q11EdgeS001G034082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e7a258ea5893c2d8 : q11EdgeS001G034082P05AtanH2 = N3.frac (2114642446795994450264391288718314356079688798555428487208277521961553493) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G034082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P05AtanH2_exact : hsum (-q11EdgeS001G034082P05AtanDown ^ 2) 2 4 = q11EdgeS001G034082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G034082P05AtanDown = N3.frac (47129007363) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47129007363 : Int) * (47129007363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2221143335021708213769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P05AtanDown ^ 2) = (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) := pow_two q11EdgeS001G034082P05AtanDown
  have hBridge8 : (q11EdgeS001G034082P05AtanDown ^ 2) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P05AtanDown ^ 2)) = N3.frac (-2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P05AtanH2 = N3.frac (2114642446795994450264391288718314356079688798555428487208277521961553493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e7a258ea5893c2d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P05AtanH3 = N3.frac (999073570854512705482663253154237550737642882615) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d15c72ec72cdbd7c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2221143335021708213769 : Int) * (999073570854512705482663253154237550737642882615 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2219085603099839253102703372601896655050552974610114356355987793725935 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P05AtanDown ^ 2)) * q11EdgeS001G034082P05AtanH3) = N3.frac (-2219085603099839253102703372601896655050552974610114356355987793725935) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2219085603099839253102703372601896655050552974610114356355987793725935 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2114642446795994450264391288718314356079688798555428487208277521961553493 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082P05AtanDown ^ 2)) * q11EdgeS001G034082P05AtanH3)) = N3.frac (2114642446795994450264391288718314356079688798555428487208277521961553493) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2114642446795994450264391288718314356079688798555428487208277521961553493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2114642446795994450264391288718314356079688798555428487208277521961553493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082P05AtanDown ^ 2)) * q11EdgeS001G034082P05AtanH3)) = q11EdgeS001G034082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P05AtanDown ^ 2) 2 3 q11EdgeS001G034082P05AtanH3 q11EdgeS001G034082P05AtanH2 q11EdgeS001G034082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b91541a72edf39c5 : q11EdgeS001G034082P05AtanH1 = N3.frac (3198233481310466417737342741727768919844407469865876828558158539829692343761703637731694208121609) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G034082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P05AtanH1_exact : hsum (-q11EdgeS001G034082P05AtanDown ^ 2) 1 5 = q11EdgeS001G034082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G034082P05AtanDown = N3.frac (47129007363) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47129007363 : Int) * (47129007363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2221143335021708213769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P05AtanDown ^ 2) = (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) := pow_two q11EdgeS001G034082P05AtanDown
  have hBridge8 : (q11EdgeS001G034082P05AtanDown ^ 2) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P05AtanDown ^ 2)) = N3.frac (-2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P05AtanH1 = N3.frac (3198233481310466417737342741727768919844407469865876828558158539829692343761703637731694208121609) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b91541a72edf39c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P05AtanH2 = N3.frac (2114642446795994450264391288718314356079688798555428487208277521961553493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e7a258ea5893c2d8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2221143335021708213769 : Int) * (2114642446795994450264391288718314356079688798555428487208277521961553493 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-4696923976654920288181790355428021669105376069852667081669834394730930237695938150425372645117 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P05AtanDown ^ 2)) * q11EdgeS001G034082P05AtanH2) = N3.frac (-4696923976654920288181790355428021669105376069852667081669834394730930237695938150425372645117) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-4696923976654920288181790355428021669105376069852667081669834394730930237695938150425372645117 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3198233481310466417737342741727768919844407469865876828558158539829692343761703637731694208121609 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082P05AtanDown ^ 2)) * q11EdgeS001G034082P05AtanH2)) = N3.frac (3198233481310466417737342741727768919844407469865876828558158539829692343761703637731694208121609) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3198233481310466417737342741727768919844407469865876828558158539829692343761703637731694208121609 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3198233481310466417737342741727768919844407469865876828558158539829692343761703637731694208121609 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082P05AtanDown ^ 2)) * q11EdgeS001G034082P05AtanH2)) = q11EdgeS001G034082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P05AtanDown ^ 2) 1 4 q11EdgeS001G034082P05AtanH2 q11EdgeS001G034082P05AtanH1 q11EdgeS001G034082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_009fc89269e11367 : q11EdgeS001G034082P05AtanH0 = N3.frac (968497521018874628628690852973321111420410108339991198469826656020424911964998451890099224252100681638821160993119868133) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G034082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P05AtanH0_exact : hsum (-q11EdgeS001G034082P05AtanDown ^ 2) 0 6 = q11EdgeS001G034082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G034082P05AtanDown = N3.frac (47129007363) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47129007363 : Int) * (47129007363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2221143335021708213769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P05AtanDown ^ 2) = (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) := pow_two q11EdgeS001G034082P05AtanDown
  have hBridge8 : (q11EdgeS001G034082P05AtanDown ^ 2) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P05AtanDown ^ 2)) = N3.frac (-2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P05AtanH0 = N3.frac (968497521018874628628690852973321111420410108339991198469826656020424911964998451890099224252100681638821160993119868133) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_009fc89269e11367
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P05AtanH1 = N3.frac (3198233481310466417737342741727768919844407469865876828558158539829692343761703637731694208121609) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b91541a72edf39c5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2221143335021708213769 : Int) * (3198233481310466417737342741727768919844407469865876828558158539829692343761703637731694208121609 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-2367911660285339161864695094217532736754667284277407428419293460189672484692817575148296268263639750654152688040078107 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P05AtanDown ^ 2)) * q11EdgeS001G034082P05AtanH1) = N3.frac (-2367911660285339161864695094217532736754667284277407428419293460189672484692817575148296268263639750654152688040078107) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-2367911660285339161864695094217532736754667284277407428419293460189672484692817575148296268263639750654152688040078107 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (968497521018874628628690852973321111420410108339991198469826656020424911964998451890099224252100681638821160993119868133 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082P05AtanDown ^ 2)) * q11EdgeS001G034082P05AtanH1)) = N3.frac (968497521018874628628690852973321111420410108339991198469826656020424911964998451890099224252100681638821160993119868133) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (968497521018874628628690852973321111420410108339991198469826656020424911964998451890099224252100681638821160993119868133 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (968497521018874628628690852973321111420410108339991198469826656020424911964998451890099224252100681638821160993119868133 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082P05AtanDown ^ 2)) * q11EdgeS001G034082P05AtanH1)) = q11EdgeS001G034082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P05AtanDown ^ 2) 0 5 q11EdgeS001G034082P05AtanH1 q11EdgeS001G034082P05AtanH0 q11EdgeS001G034082P05AtanH1_exact hBridge33
theorem q11EdgeS001G034082P05AtanP0_exact : (q11EdgeS001G034082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G034082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G034082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9e44ec840a993652 : q11EdgeS001G034082P05AtanP1 = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G034082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P05AtanP1_exact : (q11EdgeS001G034082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G034082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G034082P05AtanP1 = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9e44ec840a993652
  have hBridge2 : q11EdgeS001G034082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082P05AtanDown = N3.frac (47129007363) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47129007363 : Int) * (47129007363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2221143335021708213769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P05AtanDown ^ 2) = (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) := pow_two q11EdgeS001G034082P05AtanDown
  have hBridge10 : (q11EdgeS001G034082P05AtanDown ^ 2) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2221143335021708213769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2221143335021708213769 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P05AtanP0 * (q11EdgeS001G034082P05AtanDown ^ 2)) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2221143335021708213769 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2221143335021708213769 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P05AtanP0 * (q11EdgeS001G034082P05AtanDown ^ 2)) = q11EdgeS001G034082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P05AtanDown ^ 2) 0 q11EdgeS001G034082P05AtanP0 q11EdgeS001G034082P05AtanP1 q11EdgeS001G034082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4b8fcfd6b6fe9064 : q11EdgeS001G034082P05AtanP2 = N3.frac (4933477714711356333656010405775040601185361) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G034082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P05AtanP2_exact : (q11EdgeS001G034082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G034082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G034082P05AtanP2 = N3.frac (4933477714711356333656010405775040601185361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4b8fcfd6b6fe9064
  have hBridge2 : q11EdgeS001G034082P05AtanP1 = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9e44ec840a993652
  have hBridge3 : q11EdgeS001G034082P05AtanDown = N3.frac (47129007363) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47129007363 : Int) * (47129007363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2221143335021708213769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P05AtanDown ^ 2) = (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) := pow_two q11EdgeS001G034082P05AtanDown
  have hBridge10 : (q11EdgeS001G034082P05AtanDown ^ 2) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2221143335021708213769 : Int) * (2221143335021708213769 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4933477714711356333656010405775040601185361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P05AtanP1 * (q11EdgeS001G034082P05AtanDown ^ 2)) = N3.frac (4933477714711356333656010405775040601185361) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4933477714711356333656010405775040601185361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4933477714711356333656010405775040601185361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P05AtanP1 * (q11EdgeS001G034082P05AtanDown ^ 2)) = q11EdgeS001G034082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P05AtanDown ^ 2) 1 q11EdgeS001G034082P05AtanP1 q11EdgeS001G034082P05AtanP2 q11EdgeS001G034082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d316b429e98b2825 : q11EdgeS001G034082P05AtanP3 = N3.frac (10957961144509257558165635414900813703877510698214121091381435609) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G034082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P05AtanP3_exact : (q11EdgeS001G034082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G034082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G034082P05AtanP3 = N3.frac (10957961144509257558165635414900813703877510698214121091381435609) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d316b429e98b2825
  have hBridge2 : q11EdgeS001G034082P05AtanP2 = N3.frac (4933477714711356333656010405775040601185361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4b8fcfd6b6fe9064
  have hBridge3 : q11EdgeS001G034082P05AtanDown = N3.frac (47129007363) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47129007363 : Int) * (47129007363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2221143335021708213769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P05AtanDown ^ 2) = (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) := pow_two q11EdgeS001G034082P05AtanDown
  have hBridge10 : (q11EdgeS001G034082P05AtanDown ^ 2) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4933477714711356333656010405775040601185361 : Int) * (2221143335021708213769 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (10957961144509257558165635414900813703877510698214121091381435609 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P05AtanP2 * (q11EdgeS001G034082P05AtanDown ^ 2)) = N3.frac (10957961144509257558165635414900813703877510698214121091381435609) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10957961144509257558165635414900813703877510698214121091381435609 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (10957961144509257558165635414900813703877510698214121091381435609 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P05AtanP2 * (q11EdgeS001G034082P05AtanDown ^ 2)) = q11EdgeS001G034082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P05AtanDown ^ 2) 2 q11EdgeS001G034082P05AtanP2 q11EdgeS001G034082P05AtanP3 q11EdgeS001G034082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1590c64c01e410cf : q11EdgeS001G034082P05AtanP4 = N3.frac (24339202361553587034115378791519040609540580415545309131433218232848175802718280700321) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G034082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P05AtanP4_exact : (q11EdgeS001G034082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G034082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G034082P05AtanP4 = N3.frac (24339202361553587034115378791519040609540580415545309131433218232848175802718280700321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1590c64c01e410cf
  have hBridge2 : q11EdgeS001G034082P05AtanP3 = N3.frac (10957961144509257558165635414900813703877510698214121091381435609) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d316b429e98b2825
  have hBridge3 : q11EdgeS001G034082P05AtanDown = N3.frac (47129007363) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47129007363 : Int) * (47129007363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2221143335021708213769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P05AtanDown ^ 2) = (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) := pow_two q11EdgeS001G034082P05AtanDown
  have hBridge10 : (q11EdgeS001G034082P05AtanDown ^ 2) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10957961144509257558165635414900813703877510698214121091381435609 : Int) * (2221143335021708213769 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (24339202361553587034115378791519040609540580415545309131433218232848175802718280700321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P05AtanP3 * (q11EdgeS001G034082P05AtanDown ^ 2)) = N3.frac (24339202361553587034115378791519040609540580415545309131433218232848175802718280700321) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24339202361553587034115378791519040609540580415545309131433218232848175802718280700321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (24339202361553587034115378791519040609540580415545309131433218232848175802718280700321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P05AtanP3 * (q11EdgeS001G034082P05AtanDown ^ 2)) = q11EdgeS001G034082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P05AtanDown ^ 2) 3 q11EdgeS001G034082P05AtanP3 q11EdgeS001G034082P05AtanP4 q11EdgeS001G034082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1d94567180307c69 : q11EdgeS001G034082P05AtanP5 = N3.frac (54060857105109370693999346118068194914092101819805692748338524096821543769862280678224223119261715294919849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G034082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P05AtanP5_exact : (q11EdgeS001G034082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G034082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G034082P05AtanP5 = N3.frac (54060857105109370693999346118068194914092101819805692748338524096821543769862280678224223119261715294919849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1d94567180307c69
  have hBridge2 : q11EdgeS001G034082P05AtanP4 = N3.frac (24339202361553587034115378791519040609540580415545309131433218232848175802718280700321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1590c64c01e410cf
  have hBridge3 : q11EdgeS001G034082P05AtanDown = N3.frac (47129007363) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47129007363 : Int) * (47129007363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2221143335021708213769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P05AtanDown ^ 2) = (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) := pow_two q11EdgeS001G034082P05AtanDown
  have hBridge10 : (q11EdgeS001G034082P05AtanDown ^ 2) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24339202361553587034115378791519040609540580415545309131433218232848175802718280700321 : Int) * (2221143335021708213769 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (54060857105109370693999346118068194914092101819805692748338524096821543769862280678224223119261715294919849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P05AtanP4 * (q11EdgeS001G034082P05AtanDown ^ 2)) = N3.frac (54060857105109370693999346118068194914092101819805692748338524096821543769862280678224223119261715294919849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54060857105109370693999346118068194914092101819805692748338524096821543769862280678224223119261715294919849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (54060857105109370693999346118068194914092101819805692748338524096821543769862280678224223119261715294919849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P05AtanP4 * (q11EdgeS001G034082P05AtanDown ^ 2)) = q11EdgeS001G034082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P05AtanDown ^ 2) 4 q11EdgeS001G034082P05AtanP4 q11EdgeS001G034082P05AtanP5 q11EdgeS001G034082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d7666776405f8741 : q11EdgeS001G034082P05AtanP6 = N3.frac (120076912444574637805594048845655695899993814221717855379888801017616132429512138321937773345553838786765667262636151961813200881) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G034082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P05AtanP6_exact : (q11EdgeS001G034082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G034082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G034082P05AtanP6 = N3.frac (120076912444574637805594048845655695899993814221717855379888801017616132429512138321937773345553838786765667262636151961813200881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d7666776405f8741
  have hBridge2 : q11EdgeS001G034082P05AtanP5 = N3.frac (54060857105109370693999346118068194914092101819805692748338524096821543769862280678224223119261715294919849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1d94567180307c69
  have hBridge3 : q11EdgeS001G034082P05AtanDown = N3.frac (47129007363) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47129007363 : Int) * (47129007363 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2221143335021708213769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P05AtanDown ^ 2) = (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanDown) := pow_two q11EdgeS001G034082P05AtanDown
  have hBridge10 : (q11EdgeS001G034082P05AtanDown ^ 2) = N3.frac (2221143335021708213769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54060857105109370693999346118068194914092101819805692748338524096821543769862280678224223119261715294919849 : Int) * (2221143335021708213769 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (120076912444574637805594048845655695899993814221717855379888801017616132429512138321937773345553838786765667262636151961813200881 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P05AtanP5 * (q11EdgeS001G034082P05AtanDown ^ 2)) = N3.frac (120076912444574637805594048845655695899993814221717855379888801017616132429512138321937773345553838786765667262636151961813200881) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120076912444574637805594048845655695899993814221717855379888801017616132429512138321937773345553838786765667262636151961813200881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (120076912444574637805594048845655695899993814221717855379888801017616132429512138321937773345553838786765667262636151961813200881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P05AtanP5 * (q11EdgeS001G034082P05AtanDown ^ 2)) = q11EdgeS001G034082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P05AtanDown ^ 2) 5 q11EdgeS001G034082P05AtanP5 q11EdgeS001G034082P05AtanP6 q11EdgeS001G034082P05AtanP5_exact hBridge19
def q11EdgeS001G034082P05AtanSeries : QI := ⟨((179336966855847569465582394250703949058462460321177218015927758682297925616696923379798725855180192097545632438752896754793608059179327760377131250837941933 : Rat) / (5005 * 2 ^ 507)), ((179336966857759196446487146985207328113885130492805591581080706443387124252423024494186586799853540385230715321066656348209697817261555467970686630523244883 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G034082P05AtanShifted : QI := ⟨((179336966855847569465582394250703949058462460321177218015927758682297925616696923379798725855180192097545632438752896754793608059179327760377131250837941933 : Rat) / (5005 * 2 ^ 507)), ((179336966857759196446487146985207328113885130492805591581080706443387124252423024494186586799853540385230715321066656348209697817261555467970686630523244883 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G034082P05AtanPositive : QI := ⟨((59408664090282871039384239028932452883921109999333732753047169622104360451347798018755036103687655017504946177562400083989474223313020246101711375889074377603871445670969 : Rat) / (95462799072265625 * 2 ^ 507)), ((59408664090319332430668992399784280518607559420424937189721922726561726322193573242003964111220095237801561275410378595601447222593561248891214093781779971495557349974983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G034082P05AtanValue : QI := ⟨((1633080703921 : Rat) / 1099511627776), ((1633080703923 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0d364561e03e2e3c : q11EdgeS001G034082P05AtanSeries.lo = N3.frac (179336966855847569465582394250703949058462460321177218015927758682297925616696923379798725855180192097545632438752896754793608059179327760377131250837941933) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G034082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7831387bda5893e : q11EdgeS001G034082P05AtanSeries.hi = N3.frac (179336966857759196446487146985207328113885130492805591581080706443387124252423024494186586799853540385230715321066656348209697817261555467970686630523244883) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G034082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P05AtanSeries_exact : atser q11EdgeS001G034082P05AtanRatio = q11EdgeS001G034082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G034082P05AtanRatio q11EdgeS001G034082P05AtanDown q11EdgeS001G034082P05AtanUp q11EdgeS001G034082P05AtanH0 q11EdgeS001G034082P05AtanP6 q11EdgeS001G034082P05AtanSeries
    q11EdgeS001G034082P05AtanDown_exact q11EdgeS001G034082P05AtanUp_exact q11EdgeS001G034082P05AtanH0_exact q11EdgeS001G034082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P05AtanDown = N3.frac (47129007363) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G034082P05AtanUp = N3.frac (94258014727) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G034082P05AtanH0 = N3.frac (968497521018874628628690852973321111420410108339991198469826656020424911964998451890099224252100681638821160993119868133) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_009fc89269e11367
  have hBridge7 : q11EdgeS001G034082P05AtanP6 = N3.frac (120076912444574637805594048845655695899993814221717855379888801017616132429512138321937773345553838786765667262636151961813200881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d7666776405f8741
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (47129007363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47129007363 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G034082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (47129007363 : Int) * (968497521018874628628690852973321111420410108339991198469826656020424911964998451890099224252100681638821160993119868133 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (45644326799145789634615461802830401102695851384435072900039654804920273954387038837412087606577841193173321403084954657581746063279 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanH0) = N3.frac (45644326799145789634615461802830401102695851384435072900039654804920273954387038837412087606577841193173321403084954657581746063279) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47129007363 : Int) * (120076912444574637805594048845655695899993814221717855379888801017616132429512138321937773345553838786765667262636151961813200881 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (5659105690726664434542900090635888942633697382109794920707348465280472597978060645472479784430432011494394119376387260598281239151247086803 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanP6) = N3.frac (5659105690726664434542900090635888942633697382109794920707348465280472597978060645472479784430432011494394119376387260598281239151247086803) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5659105690726664434542900090635888942633697382109794920707348465280472597978060645472479784430432011494394119376387260598281239151247086803 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (5659105690726664434542900090635888942633697382109794920707348465280472597978060645472479784430432011494394119376387260598281239151247086803 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanP6) / (13 : Rat)) = N3.frac (5659105690726664434542900090635888942633697382109794920707348465280472597978060645472479784430432011494394119376387260598281239151247086803) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((45644326799145789634615461802830401102695851384435072900039654804920273954387038837412087606577841193173321403084954657581746063279 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (5659105690726664434542900090635888942633697382109794920707348465280472597978060645472479784430432011494394119376387260598281239151247086803 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (179336966855847569465582394250703949058462460321177218015927758682297925616696923379798725855180192097545632438752896754793608059179327760377131250837941933 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanH0) - ((q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanP6) / (13 : Rat))) = N3.frac (179336966855847569465582394250703949058462460321177218015927758682297925616696923379798725855180192097545632438752896754793608059179327760377131250837941933) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((45644326799145789634615461802830401102695851384435072900039654804920273954387038837412087606577841193173321403084954657581746063279 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (5659105690726664434542900090635888942633697382109794920707348465280472597978060645472479784430432011494394119376387260598281239151247086803 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (179336966855851926976964253782318547091532249955663045962911983224386870275015189343699168961877205906979643871401747438265527877369988436931277711094780243 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanH0) + ((q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanP6) / (13 : Rat))) = N3.frac (179336966855851926976964253782318547091532249955663045962911983224386870275015189343699168961877205906979643871401747438265527877369988436931277711094780243) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((94258014727 : Int) * 549755813888 - (47129007363 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G034082P05AtanUp - q11EdgeS001G034082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((179336966855851926976964253782318547091532249955663045962911983224386870275015189343699168961877205906979643871401747438265527877369988436931277711094780243 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (179336966857759196446487146985207328113885130492805591581080706443387124252423024494186586799853540385230715321066656348209697817261555467970686630523244883 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanH0) + ((q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G034082P05AtanUp - q11EdgeS001G034082P05AtanDown)) = N3.frac (179336966857759196446487146985207328113885130492805591581080706443387124252423024494186586799853540385230715321066656348209697817261555467970686630523244883) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G034082P05AtanSeries.lo = N3.frac (179336966855847569465582394250703949058462460321177218015927758682297925616696923379798725855180192097545632438752896754793608059179327760377131250837941933) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0d364561e03e2e3c
  have hBridge52 : q11EdgeS001G034082P05AtanSeries.hi = N3.frac (179336966857759196446487146985207328113885130492805591581080706443387124252423024494186586799853540385230715321066656348209697817261555467970686630523244883) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7831387bda5893e
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (179336966855847569465582394250703949058462460321177218015927758682297925616696923379798725855180192097545632438752896754793608059179327760377131250837941933 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (179336966855847569465582394250703949058462460321177218015927758682297925616696923379798725855180192097545632438752896754793608059179327760377131250837941933 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanH0) - ((q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanP6) / (13 : Rat))) = q11EdgeS001G034082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (179336966857759196446487146985207328113885130492805591581080706443387124252423024494186586799853540385230715321066656348209697817261555467970686630523244883 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (179336966857759196446487146985207328113885130492805591581080706443387124252423024494186586799853540385230715321066656348209697817261555467970686630523244883 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanH0) + ((q11EdgeS001G034082P05AtanDown * q11EdgeS001G034082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G034082P05AtanUp - q11EdgeS001G034082P05AtanDown)) = q11EdgeS001G034082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_19004d856630d8ed : q11EdgeS001G034082P05AtanShifted.lo = N3.frac (179336966855847569465582394250703949058462460321177218015927758682297925616696923379798725855180192097545632438752896754793608059179327760377131250837941933) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G034082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e475b6063d51952b : q11EdgeS001G034082P05AtanShifted.hi = N3.frac (179336966857759196446487146985207328113885130492805591581080706443387124252423024494186586799853540385230715321066656348209697817261555467970686630523244883) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G034082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P05AtanShifted_exact : atanS q11EdgeS001G034082P05AtanReduced = q11EdgeS001G034082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G034082P05AtanReduced q11EdgeS001G034082P05AtanRatio q11EdgeS001G034082P05AtanIndex q11EdgeS001G034082P05AtanSeries q11EdgeS001G034082P05AtanShifted
    q11EdgeS001G034082P05AtanIndex_exact q11EdgeS001G034082P05AtanRatio_exact q11EdgeS001G034082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P05AtanSeries.lo = N3.frac (179336966855847569465582394250703949058462460321177218015927758682297925616696923379798725855180192097545632438752896754793608059179327760377131250837941933) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0d364561e03e2e3c
  have hBridge5 : q11EdgeS001G034082P05AtanSeries.hi = N3.frac (179336966857759196446487146985207328113885130492805591581080706443387124252423024494186586799853540385230715321066656348209697817261555467970686630523244883) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7831387bda5893e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (179336966855847569465582394250703949058462460321177218015927758682297925616696923379798725855180192097545632438752896754793608059179327760377131250837941933 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (179336966855847569465582394250703949058462460321177218015927758682297925616696923379798725855180192097545632438752896754793608059179327760377131250837941933 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G034082P05AtanSeries.lo) = N3.frac (179336966855847569465582394250703949058462460321177218015927758682297925616696923379798725855180192097545632438752896754793608059179327760377131250837941933) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (179336966857759196446487146985207328113885130492805591581080706443387124252423024494186586799853540385230715321066656348209697817261555467970686630523244883 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (179336966857759196446487146985207328113885130492805591581080706443387124252423024494186586799853540385230715321066656348209697817261555467970686630523244883 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G034082P05AtanSeries.hi) = N3.frac (179336966857759196446487146985207328113885130492805591581080706443387124252423024494186586799853540385230715321066656348209697817261555467970686630523244883) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G034082P05AtanShifted.lo = N3.frac (179336966855847569465582394250703949058462460321177218015927758682297925616696923379798725855180192097545632438752896754793608059179327760377131250837941933) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_19004d856630d8ed
  have hBridge17 : q11EdgeS001G034082P05AtanShifted.hi = N3.frac (179336966857759196446487146985207328113885130492805591581080706443387124252423024494186586799853540385230715321066656348209697817261555467970686630523244883) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e475b6063d51952b
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (179336966855847569465582394250703949058462460321177218015927758682297925616696923379798725855180192097545632438752896754793608059179327760377131250837941933 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (179336966855847569465582394250703949058462460321177218015927758682297925616696923379798725855180192097545632438752896754793608059179327760377131250837941933 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G034082P05AtanSeries.lo) = q11EdgeS001G034082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (179336966857759196446487146985207328113885130492805591581080706443387124252423024494186586799853540385230715321066656348209697817261555467970686630523244883 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (179336966857759196446487146985207328113885130492805591581080706443387124252423024494186586799853540385230715321066656348209697817261555467970686630523244883 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G034082P05AtanSeries.hi) = q11EdgeS001G034082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G034082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dff9303d74e97062 : q11EdgeS001G034082P05AtanPositive.lo = N3.frac (59408664090282871039384239028932452883921109999333732753047169622104360451347798018755036103687655017504946177562400083989474223313020246101711375889074377603871445670969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G034082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad1f624db75056b2 : q11EdgeS001G034082P05AtanPositive.hi = N3.frac (59408664090319332430668992399784280518607559420424937189721922726561726322193573242003964111220095237801561275410378595601447222593561248891214093781779971495557349974983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G034082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P05AtanPositive_exact : atanP q11EdgeS001G034082P05AtanMagnitude = q11EdgeS001G034082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G034082P05AtanMagnitude q11EdgeS001G034082P05AtanReduced q11EdgeS001G034082P05AtanShifted q11EdgeS001G034082P05AtanPositive
    q11EdgeS001G034082P05AtanReduced_exact q11EdgeS001G034082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P05AtanMagnitude = N3.frac (11754195010178718329) (1007653815000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1007653815000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007653814999999999 rfl
  have hInt7 : (1 : Int) * 1007653815000000000 < (11754195010178718329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10746541195178718328 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G034082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G034082P05AtanShifted.lo = N3.frac (179336966855847569465582394250703949058462460321177218015927758682297925616696923379798725855180192097545632438752896754793608059179327760377131250837941933) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_19004d856630d8ed
  have hBridge24 : q11EdgeS001G034082P05AtanShifted.hi = N3.frac (179336966857759196446487146985207328113885130492805591581080706443387124252423024494186586799853540385230715321066656348209697817261555467970686630523244883) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e475b6063d51952b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (179336966857759196446487146985207328113885130492805591581080706443387124252423024494186586799853540385230715321066656348209697817261555467970686630523244883 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59408664090282871039384239028932452883921109999333732753047169622104360451347798018755036103687655017504946177562400083989474223313020246101711375889074377603871445670969 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082P05AtanShifted.hi) = N3.frac (59408664090282871039384239028932452883921109999333732753047169622104360451347798018755036103687655017504946177562400083989474223313020246101711375889074377603871445670969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (179336966855847569465582394250703949058462460321177218015927758682297925616696923379798725855180192097545632438752896754793608059179327760377131250837941933 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59408664090319332430668992399784280518607559420424937189721922726561726322193573242003964111220095237801561275410378595601447222593561248891214093781779971495557349974983 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082P05AtanShifted.lo) = N3.frac (59408664090319332430668992399784280518607559420424937189721922726561726322193573242003964111220095237801561275410378595601447222593561248891214093781779971495557349974983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G034082P05AtanPositive.lo = N3.frac (59408664090282871039384239028932452883921109999333732753047169622104360451347798018755036103687655017504946177562400083989474223313020246101711375889074377603871445670969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dff9303d74e97062
  have hBridge46 : q11EdgeS001G034082P05AtanPositive.hi = N3.frac (59408664090319332430668992399784280518607559420424937189721922726561726322193573242003964111220095237801561275410378595601447222593561248891214093781779971495557349974983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad1f624db75056b2
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (59408664090282871039384239028932452883921109999333732753047169622104360451347798018755036103687655017504946177562400083989474223313020246101711375889074377603871445670969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59408664090282871039384239028932452883921109999333732753047169622104360451347798018755036103687655017504946177562400083989474223313020246101711375889074377603871445670969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082P05AtanShifted.hi) = q11EdgeS001G034082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (59408664090319332430668992399784280518607559420424937189721922726561726322193573242003964111220095237801561275410378595601447222593561248891214093781779971495557349974983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59408664090319332430668992399784280518607559420424937189721922726561726322193573242003964111220095237801561275410378595601447222593561248891214093781779971495557349974983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082P05AtanShifted.lo) = q11EdgeS001G034082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G034082P05AtanValue_exact : atanI q11EdgeS001G034082P05AtanArgument = q11EdgeS001G034082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G034082P05AtanArgument q11EdgeS001G034082P05AtanMagnitude q11EdgeS001G034082P05AtanPositive q11EdgeS001G034082P05AtanValue
    q11EdgeS001G034082P05AtanMagnitude_exact q11EdgeS001G034082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P05AtanArgument = N3.frac (11754195010178718329) (1007653815000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1007653815000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007653814999999999 rfl
  have hInt7 : (0 : Int) * 1007653815000000000 ≤ (11754195010178718329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11754195010178718329 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G034082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082P05AtanPositive.lo = N3.frac (59408664090282871039384239028932452883921109999333732753047169622104360451347798018755036103687655017504946177562400083989474223313020246101711375889074377603871445670969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dff9303d74e97062
  have hBridge10 : q11EdgeS001G034082P05AtanPositive.hi = N3.frac (59408664090319332430668992399784280518607559420424937189721922726561726322193573242003964111220095237801561275410378595601447222593561248891214093781779971495557349974983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad1f624db75056b2
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1633080703921 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (59408664090282871039384239028932452883921109999333732753047169622104360451347798018755036103687655017504946177562400083989474223313020246101711375889074377603871445670969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23989350072091589579649371377586308828067137212019153419216035992654707051143909687527722514444922235675618056314304806564951685897085806292485559137971749133473697234944 rfl
  have hInt13 : (59408664090282871039384239028932452883921109999333732753047169622104360451347798018755036103687655017504946177562400083989474223313020246101711375889074377603871445670969 : Int) * 1099511627776 < ((1633080703921 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16008989753397155682596757608307572414228501070318588942512170299633255964005983249949735522886987692401012446758053971269844136886499135679949207914828250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G034082P05AtanPositive.lo) = N3.frac (1633080703921) 1099511627776 := root129_rdn_cert (1633080703921 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1633080703923 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (59408664090319332430668992399784280518607559420424937189721922726561726322193573242003964111220095237801561275410378595601447222593561248891214093781779971495557349974983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24080733929079683033399236710370309939654555254332309622315539547192841603032649559080000220856312085367355446792096158638670722110990900104898848673543023354471207927807 rfl
  have hInt17 : (59408664090319332430668992399784280518607559420424937189721922726561726322193573242003964111220095237801561275410378595601447222593561248891214093781779971495557349974983 : Int) * 1099511627776 ≤ (1633080703923 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15917605896409062228846892275523571302641083028005432739412666745095121412117243378397457816475597842709275056280262619196125100672594041867535918379256976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G034082P05AtanPositive.hi) = N3.frac (1633080703923) 1099511627776 := root129_rup_cert (1633080703923 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G034082P05AtanValue.lo = N3.frac (1633080703921) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G034082P05AtanValue.hi = N3.frac (1633080703923) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1633080703921 : Int) * 1099511627776 = (1633080703921 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G034082P05AtanPositive.lo) = q11EdgeS001G034082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1633080703923 : Int) * 1099511627776 = (1633080703923 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G034082P05AtanPositive.hi) = q11EdgeS001G034082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G034082P05 : EV := ⟨⟨((-750713227645 : Rat) / 1099511627776), ((-750713227643 : Rat) / 1099511627776)⟩, ⟨((466614768435 : Rat) / 1099511627776), ((116653692109 : Rat) / 274877906944)⟩, ⟨((1633080703921 : Rat) / 1099511627776), ((1633080703923 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G034082P05AtU_exact : edge q11EdgeS001G034082P05U q11EdgeS001G034082Y = q11EdgeS001G034082P05 := by
  refine q11Edge082_exact q11EdgeS001G034082P05U q11EdgeS001G034082Y q11EdgeS001G034082P05LogArgument q11EdgeS001G034082P05AtanArgument q11EdgeS001G034082P05LogValue q11EdgeS001G034082P05AtanValue q11EdgeS001G034082P05
    q11EdgeS001G034082P05LogArgument_exact q11EdgeS001G034082P05AtanArgument_exact q11EdgeS001G034082P05LogValue_exact q11EdgeS001G034082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P05U = N3.frac (152804535132323338277) (100327218950133302500) := rfl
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
  have hInt17 : 0 < (100327218950133302500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100327218950133302499 rfl
  have hInt18 : (0 : Int) * 100327218950133302500 ≤ (152804535132323338277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152804535132323338277 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G034082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40130887580053321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40130887580053320 rfl
  have hInt22 : (0 : Int) * 40130887580053321 ≤ (5239799838000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5239799838000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G034082P05LogValue.lo = N3.frac (466614768435) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G034082P05LogValue.hi = N3.frac (116653692109) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (466614768435 : Int) * (1099511627776 : Int) = (466614768435 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P05LogValue.lo) = N3.frac (466614768435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (116653692109 : Int) * (274877906944 : Int) = (116653692109 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P05LogValue.hi) = N3.frac (116653692109) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G034082P05AtanValue.lo = N3.frac (1633080703921) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G034082P05AtanValue.hi = N3.frac (1633080703923) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((466614768435 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-632896859341 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P05LogValue.lo) - (1 : Rat)) = N3.frac (-632896859341) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (100327218950133302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110310943818100221203961610240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (152804535132323338277 : Int) * (-632896859341 : Int) * (110310943818100221203961610240000 : Int) = (-96709510378308936648030030295457 : Int) * 100327218950133302500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P05LogValue.lo) - (1 : Rat))) = N3.frac (-96709510378308936648030030295457) (110310943818100221203961610240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5239799838000000 : Int) * (1633080703921 : Int) * (344721699431563191262380032 : Int) = (66851687561298295037484375 : Int) * 40130887580053321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G034082Y * q11EdgeS001G034082P05AtanValue.lo) = N3.frac (66851687561298295037484375) (344721699431563191262380032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110310943818100221203961610240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110310943818100221203961610240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-96709510378308936648030030295457 : Int) * 344721699431563191262380032 + (66851687561298295037484375 : Int) * 110310943818100221203961610240000) * (110310943818100221203961610240000 : Int) = (-75316970358693482236035030295457 : Int) * 110310943818100221203961610240000 * 344721699431563191262380032 := rfl
  have hBridge57 : ((q11EdgeS001G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P05AtanValue.lo)) = N3.frac (-75316970358693482236035030295457) (110310943818100221203961610240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((116653692109 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-158224214835 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P05LogValue.hi) - (1 : Rat)) = N3.frac (-158224214835) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (100327218950133302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5515547190905011060198080512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (152804535132323338277 : Int) * (-158224214835 : Int) * (5515547190905011060198080512000 : Int) = (-4835475518907806605644885347859 : Int) * 100327218950133302500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4835475518907806605644885347859) (5515547190905011060198080512000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5239799838000000 : Int) * (1633080703923 : Int) * (344721699431563191262380032 : Int) = (66851687561380166909953125 : Int) * 40130887580053321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G034082Y * q11EdgeS001G034082P05AtanValue.hi) = N3.frac (66851687561380166909953125) (344721699431563191262380032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5515547190905011060198080512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5515547190905011060198080512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4835475518907806605644885347859 : Int) * 344721699431563191262380032 + (66851687561380166909953125 : Int) * 5515547190905011060198080512000) * (5515547190905011060198080512000 : Int) = (-3765848517925723935085635347859 : Int) * 5515547190905011060198080512000 * 344721699431563191262380032 := rfl
  have hBridge77 : ((q11EdgeS001G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P05AtanValue.hi)) = N3.frac (-3765848517925723935085635347859) (5515547190905011060198080512000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110310943818100221203961610240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-750713227645 : Int) * 110310943818100221203961610240000 ≤ (-75316970358693482236035030295457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8463586129871879626482796986368 rfl
  have hInt80 : (-75316970358693482236035030295457 : Int) * 1099511627776 < ((-750713227645 : Int)+1) * 110310943818100221203961610240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101847357688228341577478813253631 rfl
  have hBridge81 : (rdn ((q11EdgeS001G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P05AtanValue.lo))) = N3.frac (-750713227645) 1099511627776 := root129_rdn_cert (-750713227645 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5515547190905011060198080512000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-750713227643 : Int)-1) * 5515547190905011060198080512000 < (-3765848517925723935085635347859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4748455485608323857282987196415 rfl
  have hInt84 : (-3765848517925723935085635347859 : Int) * 1099511627776 ≤ (-750713227643 : Int) * 5515547190905011060198080512000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 767091705296687202915093315584 rfl
  have hBridge85 : (rup ((q11EdgeS001G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P05AtanValue.hi))) = N3.frac (-750713227643) 1099511627776 := root129_rup_cert (-750713227643 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G034082P05.g.lo = N3.frac (-750713227645) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-750713227645 : Int) * 1099511627776 = (-750713227645 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P05AtanValue.lo))) = q11EdgeS001G034082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G034082P05.g.hi = N3.frac (-750713227643) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-750713227643 : Int) * 1099511627776 = (-750713227643 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G034082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P05AtanValue.hi))) = q11EdgeS001G034082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G034082P05.l.lo = N3.frac (466614768435) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (466614768435 : Int) * 1099511627776 = (466614768435 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P05LogValue.lo) = q11EdgeS001G034082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G034082P05.l.hi = N3.frac (116653692109) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (116653692109 : Int) * 274877906944 = (116653692109 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P05LogValue.hi) = q11EdgeS001G034082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G034082P05.a.lo = N3.frac (1633080703921) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1633080703921 : Int) * 1099511627776 = (1633080703921 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G034082P05AtanValue.lo = q11EdgeS001G034082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G034082P05.a.hi = N3.frac (1633080703923) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1633080703923 : Int) * 1099511627776 = (1633080703923 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G034082P05AtanValue.hi = q11EdgeS001G034082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G034082P05_exact : edge (q11EdgeS001G034082X - pinnedEdge 5) q11EdgeS001G034082Y = q11EdgeS001G034082P05 := by
  rw [q11EdgeS001G034082P05U_exact]
  exact q11EdgeS001G034082P05AtU_exact

end Li2Lean.P0.Q11Data
end
